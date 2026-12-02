"""Workload 5: 30-bit C_127^(7) hoisted hybrid key-switching (ModUp + InnerProduct + ModDown) on MXU.

Ring and RNS basis:
  R_{Q P} = Z_{Q P}[X, W] / (X^n + 1, C_127^(7)(W)),  N_RLWE = 18 * n (exact multiple of 256 for n in {128, 256, 512}).
  Data basis Q = prod_{l=0}^{L-1} q_l (L = 4 primes < 2^30, log2 Q ~ 120 bits),
  Special basis P_sp = prod_{m=0}^{K_sp-1} p_m (K_sp = 4 primes < 2^30, log2(Q P_sp) ~ 240 bits),
  all 8 primes congruent to 1 (mod 127 * 2n) so x + y < 2^31 never overflows signed int32.

Layout and MXU compilation (single fused Pallas kernel, 0 HBM temporaries):
  A batch of B = 256 ciphertexts shares the Galois / relinearization keys across the minor 256-lane axis,
  while each grid step processes G_pts = 16 ring evaluation points:
    [4 byte_limbs, 4 primes, 16 ring_pts] -> 256 major sublanes x 256 ciphertext lanes.
  1. ModUp (RNS BConv Q -> P_sp):
       d_hat_l = d_l * (Qhat_l^{-1} mod q_l) mod q_l         ([256, 256] s8 x s8 -> s32 MXU matmul + VMEM reduce)
       d_ext_m = sum_l d_hat_l * (Qhat_l mod p_m) mod p_m    ([256, 256] s8 x s8 -> s32 MXU matmul + VMEM reduce)
  2. Hoisted Multi-Automorphism Key InnerProduct:
       Reuses hoisted (d_in, d_ext) in VMEM across A_aut Galois automorphisms and both (b, a) RLWE components;
       each (pt in 0..16, prime in 0..4) multiplies by its own distinct evaluation-point key scalar via a
       64-block-diagonal [256, 256] balanced-digit matrix on the MXU.
  3. ModDown (RNS BConv P_sp -> Q + P_sp^{-1} mod q_l):
       u_hat_m = u_{P,m} * (Phat_m^{-1} mod p_m) mod p_m     ([256, 256] MXU matmul + VMEM reduce)
       delta_l = sum_m u_hat_m * (Phat_m mod q_l) mod q_l    ([256, 256] MXU matmul + VMEM reduce)
       out_l   = (u_{Q,l} - delta_l) * (P_sp^{-1} mod q_l)   ([256, 256] MXU matmul + VMEM reduce)
  Only the final switched R_Q ciphertexts are written to HBM.
"""
import functools
import math

import jax
import jax.numpy as jnp
import numpy as np
from jax.experimental import pallas as pl
from jax.experimental.pallas import tpu as pltpu

from .c127_gl_gemm import NL, bal4, c127_primes30, reduce_limbs_exact
from .common import carry

DEG_W = 18
L_DATA = 4
K_SP = 4
G_PTS = 16
B_CTS = 256


def _pack_16x16_bconv(mat_4x4, out_primes):
    """Compile a 4x4 modular matrix M[out_p, in_p] (out_p reduced mod out_primes[out_p]) into a
    [16, 16] balanced-digit int8 matrix [(out_p, c), (in_p, a)] and [4 c, 4 out_p] offset constants,
    then tile G_PTS = 16 copies onto the [256, 256] MXU block diagonal."""
    Wm = np.zeros((L_DATA * NL, L_DATA * NL), np.int8)
    C = np.zeros((NL, G_PTS * L_DATA, B_CTS), np.int32)
    for out_p in range(L_DATA):
        mod = out_primes[out_p]
        tot = 0
        for in_p in range(L_DATA):
            m_val = int(mat_4x4[out_p][in_p]) % mod
            for a in range(NL):
                v = (m_val * (1 << (8 * a))) % mod
                tot += v
                for c, dg in enumerate(bal4(v)):
                    Wm[out_p * NL + c, in_p * NL + a] = dg
        cb = list((128 * tot % mod).to_bytes(NL, "little"))
        for g in range(G_PTS):
            for c in range(NL):
                C[c, g * L_DATA + out_p, :] = cb[c]
    Wb = np.kron(np.eye(G_PTS, dtype=np.int8), Wm)  # [256, 256]
    return np.ascontiguousarray(Wb), np.ascontiguousarray(C)


def _reduce_vec_primes(z_256, c_const, primes_tup):
    """Reduce z_256 [256 (g, p_idx, c), B_CTS] + c_const [4 c, 64 (g, p_idx), B_CTS] modulo the 4 primes
    in `primes_tup` (each < 2^30) inside VMEM using scalar constants only (zero captured array constants!)."""
    z = z_256.reshape(G_PTS, L_DATA, NL, B_CTS)
    cc = c_const.reshape(NL, G_PTS, L_DATA, B_CTS)
    i8_per_p, val_per_p = [], []
    for idx, pr in enumerate(primes_tup):
        L = reduce_limbs_exact([z[:, idx, c, :] + cc[c, :, idx, :] for c in range(NL)], int(pr))
        val_p = L[0] | (L[1] << 8) | (L[2] << 16) | (L[3] << 24)
        i8_p = jnp.stack([(L[c] - 128).astype(jnp.int8) for c in range(NL)], axis=1)  # [G_PTS, NL, B_CTS]
        i8_per_p.append(i8_p)
        val_per_p.append(val_p)
    off_i8 = jnp.stack(i8_per_p, axis=1).reshape(256, B_CTS)  # [G_PTS, L_DATA, NL, B_CTS] -> [256, B_CTS]
    return off_i8, val_per_p


class HoistedKsPlan:
    def __init__(self, n, A_aut):
        self.n = n
        self.S = DEG_W * n
        assert self.S % G_PTS == 0
        self.n_tiles = self.S // G_PTS
        self.A_aut = A_aut
        primes = c127_primes30(2 * n, L_DATA + K_SP)
        self.q_primes = tuple(primes[:L_DATA])
        self.p_primes = tuple(primes[L_DATA:])

        Q_prod = math.prod(self.q_primes)
        P_prod = math.prod(self.p_primes)

        # ModUp: diag(Qhat_l^{-1} mod q_l), then M_up[m, l] = Qhat_l mod p_m
        qhat = [Q_prod // q for q in self.q_primes]
        qhat_inv_mat = [[pow(qhat[l], -1, self.q_primes[l]) if l == r else 0 for l in range(L_DATA)]
                        for r in range(L_DATA)]
        bconv_up_mat = [[qhat[l] % self.p_primes[m] for l in range(L_DATA)] for m in range(K_SP)]

        # ModDown: diag(Phat_m^{-1} mod p_m), then M_down[l, m] = Phat_m mod q_l, then diag(P_prod^{-1} mod q_l)
        phat = [P_prod // p for p in self.p_primes]
        phat_inv_mat = [[pow(phat[m], -1, self.p_primes[m]) if m == r else 0 for m in range(K_SP)]
                        for r in range(K_SP)]
        bconv_dn_mat = [[phat[m] % self.q_primes[l] for m in range(K_SP)] for l in range(L_DATA)]
        pinv_mat = [[pow(P_prod, -1, self.q_primes[l]) if l == r else 0 for l in range(L_DATA)]
                    for r in range(L_DATA)]

        self.W_qinv, self.C_qinv = _pack_16x16_bconv(qhat_inv_mat, self.q_primes)
        self.W_up, self.C_up = _pack_16x16_bconv(bconv_up_mat, self.p_primes)
        self.W_pinv_sp, self.C_pinv_sp = _pack_16x16_bconv(phat_inv_mat, self.p_primes)
        self.W_dn, self.C_dn = _pack_16x16_bconv(bconv_dn_mat, self.q_primes)
        self.W_pprod_inv, self.C_pprod_inv = _pack_16x16_bconv(pinv_mat, self.q_primes)

        self.W_consts = np.stack([self.W_qinv, self.W_up, self.W_pinv_sp, self.W_dn, self.W_pprod_inv], axis=0)
        self.C_consts = np.stack([self.C_qinv, self.C_up, self.C_pinv_sp, self.C_dn, self.C_pprod_inv], axis=0)


_KS_PLANS = {}


def ks_plan_for(n, A_aut):
    if (n, A_aut) not in _KS_PLANS:
        _KS_PLANS[(n, A_aut)] = HoistedKsPlan(n, A_aut)
    return _KS_PLANS[(n, A_aut)]


def compile_ksk_tiles(plan, ksk_q, ksk_p):
    """Compile pointwise evaluation keys ksk_q, ksk_p of shape [A_aut, 2 comp, S, 4 primes] into
    per-tile 64-block-diagonal [256, 256] int8 matrices and [4 c, 64, 256] int32 offset constants."""
    nt, A = plan.n_tiles, plan.A_aut
    W_ksk = np.zeros((nt, A, 2, 2, 256, 256), np.int8)
    C_ksk = np.zeros((nt, A, 2, 2, NL, G_PTS * L_DATA, B_CTS), np.int32)
    for half, (ksk_arr, primes) in enumerate(((ksk_q, plan.q_primes), (ksk_p, plan.p_primes))):
        for t in range(nt):
            for aut in range(A):
                for comp in range(2):
                    for g in range(G_PTS):
                        s_idx = t * G_PTS + g
                        for pr_i, mod in enumerate(primes):
                            kv = int(ksk_arr[aut, comp, s_idx, pr_i]) % mod
                            blk_idx = g * L_DATA + pr_i
                            r0 = blk_idx * NL
                            tot = 0
                            for a in range(NL):
                                v = (kv * (1 << (8 * a))) % mod
                                tot += v
                                for c, dg in enumerate(bal4(v)):
                                    W_ksk[t, aut, comp, half, r0 + c, r0 + a] = dg
                            cb = list((128 * tot % mod).to_bytes(NL, "little"))
                            for c in range(NL):
                                C_ksk[t, aut, comp, half, c, blk_idx, :] = cb[c]
    return W_ksk, C_ksk


def _hoisted_ks30_kernel(d_ref, wksk_ref, cksk_ref, wcon_ref, ccon_ref, o_ref, *, q_primes, p_primes, A_aut):
    # d_ref: [1, G_PTS=16, L_DATA=4, NL=4, B_CTS=256] -> [256, 256]
    d_q_i8 = d_ref[0].reshape(256, B_CTS)

    # 1. Hoisted ModUp (Q -> P_sp) in VMEM, computed ONCE and reused across all A_aut automorphisms!
    z_qhat = jnp.dot(wcon_ref[0], d_q_i8, preferred_element_type=jnp.int32)
    d_hat_i8, _ = _reduce_vec_primes(z_qhat, ccon_ref[0], q_primes)
    z_up = jnp.dot(wcon_ref[1], d_hat_i8, preferred_element_type=jnp.int32)
    d_ext_p_i8, _ = _reduce_vec_primes(z_up, ccon_ref[1], p_primes)

    # 2. Multi-automorphism key inner products + 3. Fused ModDown (P_sp -> Q) in VMEM:
    for aut in range(A_aut):
        for comp in range(2):
            zu_q = jnp.dot(wksk_ref[0, aut, comp, 0], d_q_i8, preferred_element_type=jnp.int32)
            _, u_q_vals = _reduce_vec_primes(zu_q, cksk_ref[0, aut, comp, 0], q_primes)

            zu_p = jnp.dot(wksk_ref[0, aut, comp, 1], d_ext_p_i8, preferred_element_type=jnp.int32)
            u_p_i8, _ = _reduce_vec_primes(zu_p, cksk_ref[0, aut, comp, 1], p_primes)

            z_phat = jnp.dot(wcon_ref[2], u_p_i8, preferred_element_type=jnp.int32)
            u_phat_i8, _ = _reduce_vec_primes(z_phat, ccon_ref[2], p_primes)

            z_dn = jnp.dot(wcon_ref[3], u_phat_i8, preferred_element_type=jnp.int32)
            _, delta_vals = _reduce_vec_primes(z_dn, ccon_ref[3], q_primes)

            # Exact signed int32 subtraction modulo q_l (< 2^30, zero overflow, scalar q_l):
            diff_per_p = []
            for idx, ql in enumerate(q_primes):
                df = u_q_vals[idx] - delta_vals[idx]
                df = jnp.where(df < 0, df + int(ql), df)
                diff_per_p.append(jnp.stack([(((df >> (8 * c)) & 255) - 128).astype(jnp.int8) for c in range(NL)],
                                            axis=1))
            diff_i8 = jnp.stack(diff_per_p, axis=1).reshape(256, B_CTS)

            z_fin = jnp.dot(wcon_ref[4], diff_i8, preferred_element_type=jnp.int32)
            out_i8, _ = _reduce_vec_primes(z_fin, ccon_ref[4], q_primes)
            o_ref[0, aut, comp] = out_i8.reshape(G_PTS, L_DATA, NL, B_CTS)


def make_hoisted_ks30_pallas(plan, interpret=False):
    nt, A = plan.n_tiles, plan.A_aut

    def f(d_in, W_ksk, C_ksk, W_consts, C_consts):
        """d_in: int8 [n_tiles, 16 pts, 4 primes, 4 limbs, 256 cts] offset-128 input R_Q batch;
        returns int8 [n_tiles, A_aut, 2 comp, 16 pts, 4 primes, 4 limbs, 256 cts] switched R_Q batch."""
        return pl.pallas_call(
            functools.partial(_hoisted_ks30_kernel, q_primes=plan.q_primes, p_primes=plan.p_primes, A_aut=A),
            out_shape=jax.ShapeDtypeStruct((nt, A, 2, G_PTS, L_DATA, NL, B_CTS), jnp.int8),
            grid=(nt,),
            in_specs=[
                pl.BlockSpec((1, G_PTS, L_DATA, NL, B_CTS), lambda t: (t, 0, 0, 0, 0)),
                pl.BlockSpec((1, A, 2, 2, 256, 256), lambda t: (t, 0, 0, 0, 0, 0)),
                pl.BlockSpec((1, A, 2, 2, NL, G_PTS * L_DATA, B_CTS), lambda t: (t, 0, 0, 0, 0, 0, 0)),
                pl.BlockSpec((5, 256, 256), lambda t: (0, 0, 0)),
                pl.BlockSpec((5, NL, G_PTS * L_DATA, B_CTS), lambda t: (0, 0, 0, 0)),
            ],
            out_specs=pl.BlockSpec((1, A, 2, G_PTS, L_DATA, NL, B_CTS), lambda t: (t, 0, 0, 0, 0, 0, 0)),
            compiler_params=pltpu.CompilerParams(dimension_semantics=("parallel",), vmem_limit_bytes=32 * 2**20),
            interpret=interpret,
        )(d_in, W_ksk, C_ksk, W_consts, C_consts)

    return f


def make_hoisted_ks30_xla(plan):
    """Pure-XLA formulation of the exact same hoisted ModUp + InnerProduct + ModDown pipeline."""
    nt, A = plan.n_tiles, plan.A_aut
    q_primes, p_primes = plan.q_primes, plan.p_primes

    def _bconv_batched(w_256, d_nt_256, c_const, primes):
        # d_nt_256: [nt, 256, B_CTS], w_256: [256, 256] or [nt, 256, 256]
        if w_256.ndim == 2:
            z = jnp.einsum("ij,tjb->tib", w_256, d_nt_256, preferred_element_type=jnp.int32)
        else:
            z = jnp.einsum("tij,tjb->tib", w_256, d_nt_256, preferred_element_type=jnp.int32)
        # Vectorize _reduce_vec_primes over nt:
        zv = z.reshape(nt * G_PTS, L_DATA, NL, B_CTS)
        if c_const.ndim == 3:
            cc = jnp.broadcast_to(c_const[:, None, :, :], (NL, nt, G_PTS * L_DATA, B_CTS))
        else:
            cc = c_const.transpose(1, 0, 2, 3)
        cc = cc.reshape(NL, nt * G_PTS, L_DATA, B_CTS)

        mb = [np.zeros((1, L_DATA, 1), np.int32) for _ in range(NL)]
        inv_f = np.zeros((1, L_DATA, 1), np.float32)
        p_vec = np.zeros((1, L_DATA, 1), np.int32)
        for idx, pr in enumerate(primes):
            pb = list(int(pr).to_bytes(NL, "little"))
            for c in range(NL):
                mb[c][0, idx, 0] = pb[c]
            inv_f[0, idx, 0] = np.float32(1.0 / pr)
            p_vec[0, idx, 0] = pr
        mb_j = [jnp.asarray(m) for m in mb]
        inv_j = jnp.asarray(inv_f)

        L, h = carry([zv[:, :, c, :] + cc[c] for c in range(NL)])
        vf = h.astype(jnp.float32) * np.float32(2.0 ** 32)
        for c in range(NL - 1, -1, -1):
            vf = vf + L[c].astype(jnp.float32) * np.float32(2.0 ** (8 * c))
        qhat = jnp.floor(vf * inv_j).astype(jnp.int32)
        L2, h2 = carry([L[c] - qhat * mb_j[c] for c in range(NL)] + [h])
        L, h = L2[:NL], L2[NL] + (h2 << 8)
        neg = h < 0
        A_l, _ = carry([L[c] + mb_j[c] for c in range(NL)])
        L = [jnp.where(neg, A_l[c], L[c]) for c in range(NL)]
        S_l, hs = carry([L[c] - mb_j[c] for c in range(NL)])
        ge = hs >= 0
        L = [jnp.where(ge, S_l[c], L[c]) for c in range(NL)]
        val = (L[0] | (L[1] << 8) | (L[2] << 16) | (L[3] << 24)).reshape(nt, G_PTS, L_DATA, B_CTS)
        i8 = jnp.stack([(L[c] - 128).astype(jnp.int8) for c in range(NL)], axis=2).reshape(nt, 256, B_CTS)
        return i8, val, jnp.asarray(p_vec)[None]

    def f(d_in, W_ksk, C_ksk, W_consts, C_consts):
        d_q = d_in.reshape(nt, 256, B_CTS)
        d_hat, _, _ = _bconv_batched(W_consts[0], d_q, C_consts[0], q_primes)
        d_ext_p, _, _ = _bconv_batched(W_consts[1], d_hat, C_consts[1], p_primes)
        outs = []
        for aut in range(A):
            comp_outs = []
            for comp in range(2):
                _, u_q_val, q_vec = _bconv_batched(W_ksk[:, aut, comp, 0], d_q, C_ksk[:, aut, comp, 0], q_primes)
                u_p_i8, _, _ = _bconv_batched(W_ksk[:, aut, comp, 1], d_ext_p, C_ksk[:, aut, comp, 1], p_primes)
                u_phat, _, _ = _bconv_batched(W_consts[2], u_p_i8, C_consts[2], p_primes)
                _, delta_val, _ = _bconv_batched(W_consts[3], u_phat, C_consts[3], q_primes)
                diff = u_q_val - delta_val
                diff = jnp.where(diff < 0, diff + q_vec, diff)
                diff_i8 = jnp.stack([(((diff >> (8 * c)) & 255) - 128).astype(jnp.int8) for c in range(NL)],
                                    axis=3).reshape(nt, 256, B_CTS)
                fin_i8, _, _ = _bconv_batched(W_consts[4], diff_i8, C_consts[4], q_primes)
                comp_outs.append(fin_i8.reshape(nt, G_PTS, L_DATA, NL, B_CTS))
            outs.append(jnp.stack(comp_outs, axis=1))
        return jnp.stack(outs, axis=1)

    return f


def inputs(rng, n, A_aut):
    plan = ks_plan_for(n, A_aut)
    nt, S = plan.n_tiles, plan.S
    d_raw = np.zeros((S, L_DATA, B_CTS), np.uint32)
    ksk_q = np.zeros((A_aut, 2, S, L_DATA), np.uint32)
    ksk_p = np.zeros((A_aut, 2, S, K_SP), np.uint32)
    for l, ql in enumerate(plan.q_primes):
        d_raw[:, l, :] = rng.integers(0, ql, (S, B_CTS), dtype=np.int64).astype(np.uint32)
        ksk_q[:, :, :, l] = rng.integers(0, ql, (A_aut, 2, S), dtype=np.int64).astype(np.uint32)
    for m, pm in enumerate(plan.p_primes):
        ksk_p[:, :, :, m] = rng.integers(0, pm, (A_aut, 2, S), dtype=np.int64).astype(np.uint32)

    d_planes = np.stack([(((d_raw >> (8 * c)) & 255).astype(np.int16) - 128).astype(np.int8) for c in range(NL)],
                        axis=2)  # [S, 4 primes, 4 limbs, B_CTS]
    d_in = np.ascontiguousarray(d_planes.reshape(nt, G_PTS, L_DATA, NL, B_CTS))
    W_ksk, C_ksk = compile_ksk_tiles(plan, ksk_q, ksk_p)
    return (d_in, W_ksk, C_ksk, plan.W_consts, plan.C_consts), dict(d=d_raw, ksk_q=ksk_q, ksk_p=ksk_p)


def ref(rd, n, A_aut, tile_slice=None):
    """Exact Python-int RNS fast BConv ModUp + multi-automorphism key inner product + ModDown."""
    plan = ks_plan_for(n, A_aut)
    q_primes, p_primes = plan.q_primes, plan.p_primes
    Q_prod, P_prod = math.prod(q_primes), math.prod(p_primes)
    qhat = [Q_prod // q for q in q_primes]
    qhat_inv = [pow(qhat[l], -1, q_primes[l]) for l in range(L_DATA)]
    phat = [P_prod // p for p in p_primes]
    phat_inv = [pow(phat[m], -1, p_primes[m]) for m in range(K_SP)]
    pprod_inv = [pow(P_prod, -1, q_primes[l]) for l in range(L_DATA)]

    tiles = range(plan.n_tiles) if tile_slice is None else range(tile_slice.start or 0, tile_slice.stop)
    out = np.zeros((len(tiles), A_aut, 2, G_PTS, L_DATA, NL, B_CTS), np.int8)
    d_raw = rd["d"].astype(np.int64)
    ksk_q = rd["ksk_q"].astype(np.int64)
    ksk_p = rd["ksk_p"].astype(np.int64)

    for ti, t in enumerate(tiles):
        for g in range(G_PTS):
            s = t * G_PTS + g
            # 1. Exact fast BConv ModUp on all 256 ciphertexts at ring slot s:
            d_hat = [(d_raw[s, l] * qhat_inv[l]) % q_primes[l] for l in range(L_DATA)]
            d_ext_p = []
            for m, pm in enumerate(p_primes):
                acc_p = np.zeros(B_CTS, np.int64)
                for l in range(L_DATA):
                    acc_p = (acc_p + d_hat[l] * (qhat[l] % pm)) % pm
                d_ext_p.append(acc_p)

            # 2. Multi-automorphism key inner products + 3. Exact fast BConv ModDown:
            for aut in range(A_aut):
                for comp in range(2):
                    u_q = [(d_raw[s, l] * ksk_q[aut, comp, s, l]) % q_primes[l] for l in range(L_DATA)]
                    u_p = [(d_ext_p[m] * ksk_p[aut, comp, s, m]) % p_primes[m] for m in range(K_SP)]
                    u_phat = [(u_p[m] * phat_inv[m]) % p_primes[m] for m in range(K_SP)]
                    for l, ql in enumerate(q_primes):
                        delta_l = np.zeros(B_CTS, np.int64)
                        for m in range(K_SP):
                            delta_l = (delta_l + u_phat[m] * (phat[m] % ql)) % ql
                        fin_l = ((u_q[l] - delta_l) % ql) * pprod_inv[l] % ql
                        for c in range(NL):
                            out[ti, aut, comp, g, l, c] = (((fin_l >> (8 * c)) & 255) - 128).astype(np.int8)
    return out


def impl(n, A_aut, interpret=False, **kw):
    return make_hoisted_ks30_pallas(ks_plan_for(n, A_aut), interpret=interpret)


def count(n, A_aut):
    plan = ks_plan_for(n, A_aut)
    return make_hoisted_ks30_xla(plan), arg_specs(n, A_aut)


def arg_specs(n, A_aut):
    nt = (DEG_W * n) // G_PTS
    return [
        ((nt, G_PTS, L_DATA, NL, B_CTS), jnp.int8),
        ((nt, A_aut, 2, 2, 256, 256), jnp.int8),
        ((nt, A_aut, 2, 2, NL, G_PTS * L_DATA, B_CTS), jnp.int32),
        ((5, 256, 256), jnp.int8),
        ((5, NL, G_PTS * L_DATA, B_CTS), jnp.int32),
    ]


def prepare(rng, n, A_aut, check_tiles=4):
    args, rd = inputs(rng, n, A_aut)
    ts = slice(0, min(check_tiles, (DEG_W * n) // G_PTS))
    exp = ref(rd, n, A_aut, tile_slice=ts)
    return args, lambda o: bool((np.asarray(o)[ts] == exp).all())


KERNELS = [dict(
    name="c127_hoisted_ks30",
    module=__name__,
    cfgs={
        "mac": dict(n=16, A_aut=2),           # 18 tiles (288 ring pts), fast exactness check
        "n256_A5": dict(n=256, A_aut=5),      # N_RLWE = 4,608, 5 hoisted W-trace automorphisms (sigma^{1,2,3,6,9})
        "n512_A5": dict(n=512, A_aut=5),      # N_RLWE = 9,216, 5 hoisted W-trace automorphisms
    },
    inputs=inputs, ref=ref, impl=impl, count=count, arg_specs=arg_specs, prepare=prepare,
)]
