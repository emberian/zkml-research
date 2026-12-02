"""Workload 4: 30-bit Gentry-Lee / C_127^(7) encrypted matrix-FHE contraction on the int8 MXU.

Ring and arithmetic:
  R_p = Z_p[X, W] / (X^n + 1, C_127^(7)(W)),  deg_W = 18,  N_RLWE = 18 * n.
  Prime p < 2^30 with p = 1 (mod 127 * 2n), so any two canonical residues x, y in [0, p) satisfy
  x + y < 2p < 2^31 and never overflow signed int32.

  The Gaussian-period subring O_W = C_127^(7) splits completely modulo p via the 18x18 Hankel
  slot matrix Omega[l, w] = omega_{(l + w) mod 18}, omega_k = sum_{i=0}^6 zeta^(3^k * 2^i mod 127).
  Each 30-bit residue is stored planar across 4 major offset-128 int8 byte limbs [limbs, slots, rows, cols]
  so limb and slot axes are never minor.

Fused single-Pallas-kernel datapath (zero HBM temporaries):
  1. BAT 18x18 W-slot transform maps normal-basis W-coordinates U[18, 4, bm, bk] onto the 18
     evaluation slots U_hat[18, 4, bm, bk] via one 256-aligned int8 MXU matmul + VMEM limb reduction.
  2. Runtime x runtime 4-limb byte-decomposed contraction [B_u; A_u] @ [B'_v^T, A'_v^T] accumulates
     the 4x4 = 16 s8 x s8 -> s32 products into 2*4 - 1 = 7 equal-radix int32 diagonals per slot,
     reduces the 68-bit diagonal sum modulo p in VMEM via a 3-stage int32/float32 quotient cascade
     (each stage quotient < 2^17 << 2^22, zero 64-bit types), and accumulates across K-tiles mod p
     in signed int32 before writing canonical offset-128 int8 limbs directly to HBM.
"""
import functools

import jax
import jax.numpy as jnp
import numpy as np
from jax.experimental import pallas as pl
from jax.experimental.pallas import tpu as pltpu

from .common import carry
from .rns_ntt import _is_prime

DEG_W = 18
NL = 4
BM = 256
BN = 256
BK = 256


def c127_primes30(two_n, count=1):
    """Largest `count` primes below 2^30 with p = 1 (mod 127 * two_n)."""
    step = 127 * two_n
    p = ((1 << 30) - 1) // step * step + 1
    out = []
    while len(out) < count:
        if p < (1 << 28):
            raise ValueError("insufficient 30-bit primes for step")
        if _is_prime(p):
            out.append(p)
        p -= step
    return out


def slot_matrix_c127(p):
    """18x18 Gaussian-period evaluation matrix Omega[l, w] = omega_{(l + w) mod 18} mod p."""
    assert (p - 1) % 127 == 0
    zeta = next(pow(g, (p - 1) // 127, p) for g in range(2, p) if pow(g, (p - 1) // 127, p) != 1)
    omega = [sum(pow(zeta, (pow(3, k, 127) << i) % 127, p) for i in range(7)) % p for k in range(DEG_W)]
    return [[omega[(l + w) % DEG_W] for w in range(DEG_W)] for l in range(DEG_W)]


def bal4(v):
    """4 balanced base-256 digits in [-128, 127] for 0 <= v < 2^30."""
    d = []
    for _ in range(NL):
        r = v % 256
        if r >= 128:
            r -= 256
        d.append(r)
        v = (v - r) // 256
    assert v == 0
    return d


def reduce_limbs_exact(z, mod):
    """Exact VPU modular reduction of nl int32 limb arrays (value V = sum_c 256^c z_c) modulo `mod` < 2^30,
    requiring |z_c| <= 2^27 and |V| / mod < 2^21. Uses all limbs in the float32 quotient estimate so
    truncation error is zero and float32 rounding error is < 0.05 << 1."""
    nl = len(z)
    mb = list(mod.to_bytes(nl, "little"))
    L, h = carry(z)
    f32 = jnp.float32
    vf = h.astype(f32) * np.float32(2.0 ** (8 * nl))
    for c in range(nl - 1, -1, -1):
        vf = vf + L[c].astype(f32) * np.float32(2.0 ** (8 * c))
    qhat = jnp.floor(vf * np.float32(1.0 / mod)).astype(jnp.int32)
    L, h2 = carry([L[c] - qhat * mb[c] for c in range(nl)] + [h])
    L, h = L[:nl], L[nl] + (h2 << 8)
    neg = h < 0
    A, _ = carry([L[c] + mb[c] for c in range(nl)])
    L = [jnp.where(neg, A[c], L[c]) for c in range(nl)]
    S, hs = carry([L[c] - mb[c] for c in range(nl)])
    ge = hs >= 0
    return [jnp.where(ge, S[c], L[c]) for c in range(nl)]


def reduce_diag30_to_i32(diags, p):
    """Reduce 7 base-256 int32 diagonal accumulators D^(0..6) (0 <= V < 256 * p^2 < 2^68) modulo p < 2^30
    into a single canonical int32 residue in [0, p) using three exact 16-bit stages (quotients < 2^17)."""
    B, h = carry(diags)                                       # B[0..6] in [0, 255], h in [0, 1024)
    top = reduce_limbs_exact([B[4], B[5], B[6], h], p)        # V_top < 2^36 -> V_top / p < 2^7
    mid = reduce_limbs_exact([B[2], B[3], top[0], top[1], top[2], top[3]], p)[:4]   # V_mid / p < 2^17
    bot = reduce_limbs_exact([B[0], B[1], mid[0], mid[1], mid[2], mid[3]], p)[:4]   # V_bot / p < 2^17
    return bot[0] | (bot[1] << 8) | (bot[2] << 16) | (bot[3] << 24)


class C127GemmPlan:
    def __init__(self, n, K):
        assert (2 * n) % BM == 0 and K % BK == 0
        self.n = n
        self.M = 2 * n
        self.K = K
        self.p = c127_primes30(2 * n, 1)[0]
        self.omega = slot_matrix_c127(self.p)

        # BAT 18x18 W-slot matrix padded from (72, 72) to (256, 256) so both v5e (128) and v6e (256)
        # MXU edges are filled cleanly with zero R2 underfill.
        W_bat = np.zeros((256, 256), np.int8)
        C_bat = np.zeros((NL, 32, 256), np.int32)
        for l in range(DEG_W):
            tot = 0
            for w in range(DEG_W):
                for a in range(NL):
                    v = (self.omega[l][w] * (1 << (8 * a))) % self.p
                    tot += v
                    for c, dg in enumerate(bal4(v)):
                        W_bat[l * NL + c, w * NL + a] = dg
            for c, byte in enumerate((128 * tot % self.p).to_bytes(NL, "little")):
                C_bat[c, l, :] = byte
        self.W_bat = W_bat
        self.C_bat = C_bat


_PLANS = {}


def plan_for(n, K):
    if (n, K) not in _PLANS:
        _PLANS[(n, K)] = C127GemmPlan(n, K)
    return _PLANS[(n, K)]


def _gl_gemm30_kernel(u_ref, v_ref, wbat_ref, cbat_ref, o_ref, acc_ref, *, p, nk):
    @pl.when(pl.program_id(2) == 0)
    def _():
        acc_ref[...] = jnp.zeros_like(acc_ref)

    # 1. BAT 18x18 W-slot transform on U tile: [NL=4, 18, BM, BK] -> [18, NL=4, BM*BK] -> pad 72->256 -> MXU dot.
    u_in = u_ref[...].transpose(1, 0, 2, 3).reshape(DEG_W * NL, BM * BK)
    u_pad = jnp.pad(u_in, ((0, 256 - DEG_W * NL), (0, 0)))
    z_bat = jnp.dot(wbat_ref[...], u_pad, preferred_element_type=jnp.int32)[:DEG_W * NL]
    z_bat = z_bat.reshape(DEG_W, NL, BM * BK)

    # Reduce all 18 W-slots simultaneously (padded 18->32 sublanes to match cbat_ref [4, 32, 256]):
    z_pad = jnp.pad(z_bat, ((0, 32 - DEG_W), (0, 0), (0, 0))).reshape(32, NL, BM, BK)
    c_b = cbat_ref[...]  # [4, 32, 256]
    u_hat_limbs = reduce_limbs_exact([z_pad[:, c] + c_b[c, :, None, :] for c in range(NL)], p)
    u_hat = jnp.stack([(u_hat_limbs[c] - 128).astype(jnp.int8) for c in range(NL)], axis=0)  # [4, 32, BM, BK]

    # 2. Runtime x runtime 4-limb diagonal-grouped GEMM per evaluation slot s in 0..18:
    v_tile = v_ref[...]  # [4, 18, BK, BN]
    for s in range(DEG_W):
        us = [u_hat[a, s] for a in range(NL)]
        vs = [v_tile[b, s] for b in range(NL)]
        su = [us[a].astype(jnp.int32).sum(axis=1, keepdims=True) for a in range(NL)]
        sv = [vs[b].astype(jnp.int32).sum(axis=0, keepdims=True) for b in range(NL)]
        diags = [jnp.zeros((BM, BN), jnp.int32) for _ in range(2 * NL - 1)]
        for a in range(NL):
            for b in range(NL):
                prod = jnp.dot(us[a], vs[b], preferred_element_type=jnp.int32)
                corr = (su[a] << 7) + (sv[b] << 7) + (16384 * BK)
                diags[a + b] = diags[a + b] + prod + corr
        r_s = reduce_diag30_to_i32(diags, p)
        # Since p < 2^30, acc_ref[s] + r_s < 2*p < 2^31 NEVER overflows signed int32!
        tot = acc_ref[s] + r_s
        acc_ref[s] = jnp.where(tot >= p, tot - p, tot)

    @pl.when(pl.program_id(2) == nk - 1)
    def _():
        fin = acc_ref[...]  # [18, BM, BN] canonical in [0, p)
        for c in range(NL):
            o_ref[c] = (((fin >> (8 * c)) & 255) - 128).astype(jnp.int8)


def make_c127_gl_gemm30_pallas(plan, interpret=False):
    M, K, p = plan.M, plan.K, plan.p
    nk = K // BK

    def f(u_coeff, v_slot, W_bat, C_bat):
        """u_coeff: int8 [4 limbs, 18 w_coords, 2n, K] offset-128 normal-basis W-coordinates;
        v_slot: int8 [4 limbs, 18 slots, K, 2n] offset-128 evaluation-slot right operand;
        returns int8 [4 limbs, 18 slots, 2n, 2n] canonical offset-128 encrypted contraction."""
        return pl.pallas_call(
            functools.partial(_gl_gemm30_kernel, p=p, nk=nk),
            out_shape=jax.ShapeDtypeStruct((NL, DEG_W, M, M), jnp.int8),
            grid=(M // BM, M // BN, nk),
            in_specs=[
                pl.BlockSpec((NL, DEG_W, BM, BK), lambda i, j, k: (0, 0, i, k)),
                pl.BlockSpec((NL, DEG_W, BK, BN), lambda i, j, k: (0, 0, k, j)),
                pl.BlockSpec((256, 256), lambda i, j, k: (0, 0)),
                pl.BlockSpec((NL, 32, 256), lambda i, j, k: (0, 0, 0)),
            ],
            out_specs=pl.BlockSpec((NL, DEG_W, BM, BN), lambda i, j, k: (0, 0, i, j)),
            scratch_shapes=[pltpu.VMEM((DEG_W, BM, BN), jnp.int32)],
            compiler_params=pltpu.CompilerParams(
                dimension_semantics=("parallel", "parallel", "arbitrary"),
                vmem_limit_bytes=64 * 2**20,
            ),
            interpret=interpret,
        )(u_coeff, v_slot, W_bat, C_bat)

    return f


def make_c127_gl_gemm30_xla(plan):
    """Pure-XLA formulation of the exact same algorithm for StableHLO op/byte bound counting."""
    M, K, p = plan.M, plan.K, plan.p

    def f(u_coeff, v_slot, W_bat72, C_bat18):
        # 1. BAT 18x18 W-slot transform: [72, 72] @ [72, M*K]
        u_flat = u_coeff.transpose(1, 0, 2, 3).reshape(DEG_W * NL, M * K)
        z_bat = jnp.dot(W_bat72, u_flat, preferred_element_type=jnp.int32).reshape(DEG_W, NL, M, K)
        u_limbs = reduce_limbs_exact([z_bat[:, c] + C_bat18[c, :, None, None] for c in range(NL)], p)
        u_hat = jnp.stack([(u_limbs[c] - 128).astype(jnp.int8) for c in range(NL)], axis=0)  # [4, 18, M, K]

        # 2. 4x4 diagonal-grouped contraction per slot across K in BK=256 chunks:
        nk = K // BK
        acc = jnp.zeros((DEG_W, M, M), jnp.int32)
        for kc in range(nk):
            uc = u_hat[:, :, :, kc * BK:(kc + 1) * BK]
            vc = v_slot[:, :, kc * BK:(kc + 1) * BK, :]
            su = uc.astype(jnp.int32).sum(axis=3, keepdims=True)
            sv = vc.astype(jnp.int32).sum(axis=2, keepdims=True)
            diags = [jnp.zeros((DEG_W, M, M), jnp.int32) for _ in range(2 * NL - 1)]
            for a in range(NL):
                for b in range(NL):
                    prod = jnp.einsum("smk,skn->smn", uc[a], vc[b], preferred_element_type=jnp.int32)
                    corr = (su[a] << 7) + (sv[b] << 7) + (16384 * BK)
                    diags[a + b] = diags[a + b] + prod + corr
            r_chunk = reduce_diag30_to_i32(diags, p)
            tot = acc + r_chunk
            acc = jnp.where(tot >= p, tot - p, tot)
        return jnp.stack([(((acc >> (8 * c)) & 255) - 128).astype(jnp.int8) for c in range(NL)], axis=0)

    return f


def _to_offset_planes30(arr_u32):
    """uint32 [18, R, C] canonical (< 2^30) -> int8 [4, 18, R, C] offset-128 byte planes."""
    planes = [(((arr_u32 >> (8 * a)) & 255).astype(np.int16) - 128).astype(np.int8) for a in range(NL)]
    return np.ascontiguousarray(np.stack(planes, axis=0))


def inputs(rng, n, K):
    plan = plan_for(n, K)
    M, p = plan.M, plan.p
    u_raw = rng.integers(0, p, (DEG_W, M, K), dtype=np.int64).astype(np.uint32)
    v_raw = rng.integers(0, p, (DEG_W, K, M), dtype=np.int64).astype(np.uint32)
    u_coeff = _to_offset_planes30(u_raw)
    v_slot = _to_offset_planes30(v_raw)
    return (u_coeff, v_slot, plan.W_bat, plan.C_bat), dict(u=u_raw, v=v_raw)


def ref(rd, n, K, row_slice=None):
    """Exact Python-int / int64 reference: Omega W-slot transform followed by per-slot modular GEMM."""
    plan = plan_for(n, K)
    p = plan.p
    om = np.array(plan.omega, dtype=np.int64)  # [18, 18]
    u = rd["u"].astype(np.int64)               # [18, M, K]
    if row_slice is not None:
        u = u[:, row_slice, :]
    v = rd["v"].astype(np.int64)               # [18, K, M]
    # Exact W-slot evaluation: sum_w om[s, w] * u[w] < 18 * 2^60 < 2^65, reduce pairwise mod p:
    u_hat = np.zeros_like(u)
    for s in range(DEG_W):
        acc = np.zeros(u.shape[1:], dtype=np.int64)
        for w in range(DEG_W):
            acc = (acc + (om[s, w] * u[w]) % p) % p
        u_hat[s] = acc
    # Exact per-slot GEMM in chunks of 8 (8 * p^2 < 8 * 2^60 = 2^63 - 1, exact in signed int64):
    out = np.zeros((DEG_W, u_hat.shape[1], v.shape[2]), dtype=np.uint32)
    for s in range(DEG_W):
        acc = np.zeros((u_hat.shape[1], v.shape[2]), dtype=np.int64)
        for k0 in range(0, K, 8):
            acc = (acc + (u_hat[s, :, k0:k0 + 8] @ v[s, k0:k0 + 8, :]) % p) % p
        out[s] = acc.astype(np.uint32)
    return _to_offset_planes30(out)


def impl(n, K, interpret=False, **kw):
    return make_c127_gl_gemm30_pallas(plan_for(n, K), interpret=interpret)


def count(n, K):
    plan = plan_for(n, K)
    M = plan.M
    return make_c127_gl_gemm30_xla(plan), [
        ((NL, DEG_W, M, K), jnp.int8),
        ((NL, DEG_W, K, M), jnp.int8),
        ((DEG_W * NL, DEG_W * NL), jnp.int8),
        ((NL, DEG_W), jnp.int32),
    ]


def arg_specs(n, K):
    M = 2 * n
    return [
        ((NL, DEG_W, M, K), jnp.int8),
        ((NL, DEG_W, K, M), jnp.int8),
        ((256, 256), jnp.int8),
        ((NL, 32, 256), jnp.int32),
    ]


def prepare(rng, n, K, check_rows=32):
    args, rd = inputs(rng, n, K)
    rows = slice(0, min(check_rows, 2 * n))
    exp = ref(rd, n, K, row_slice=rows)
    return args, lambda o: bool((np.asarray(o)[:, :, rows, :] == exp).all())


KERNELS = [dict(
    name="c127_gl_gemm30",
    module=__name__,
    cfgs={
        "mac": dict(n=128, K=256),
        "n256_K512": dict(n=256, K=512),     # N_RLWE = 4,608 (18 x 256), 512x512x512 per slot
        "n512_K1024": dict(n=512, K=1024),   # N_RLWE = 9,216 (18 x 512), 1024x1024x1024 per slot
    },
    inputs=inputs, ref=ref, impl=impl, count=count, arg_specs=arg_specs, prepare=prepare,
)]
