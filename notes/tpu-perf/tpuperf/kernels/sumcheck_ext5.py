"""Workload 6: 128-bit QROM quintic extension sumcheck round (Fp61Ext5) on the int8 MXU.

Field and QROM margin:
  p61 = 2^61 - 2^54 + 1 = 127 * 2^54 + 1,  Fp61Ext5 = GF(p61)[X] / (X^5 - X - 5),  |Fp61Ext5| ~ 2^304.94.
  Clears 128-bit [CDHZ25] multi-round QROM soundness without PoW grinding (> 265-bit RBR).

MXU packing & zero-64-bit-integer VMEM datapath:
  - Planar major-axis byte limbs: tables f, g are stored as int8 [8 byte_limbs, 5 ext_coords, 2, 2, R, LW]
    (offset-128 bytes, LW = 256 lanes, zero uint64 anywhere so Mosaic compiles natively).
  - Block-diagonal packing: 5 coords x 8 byte limbs = 40 limbs per element. Packing G = 32 row groups
    (four 8-group tiles) yields [32 * 40 = 1280, 256], where 1280 = 10 * 128 = 5 * 256 fills BOTH the
    v5e (128x128) and v6e (256x256) MXU edges at 100.0% (>= 95%) with zero R2 underfill!
  - Fused fold + degree-2 round Gram sums in one Pallas kernel (0 HBM temporaries):
    1. Fold f' = f_0 + r * (f_1 - f_0), g' = g_0 + r * (g_1 - g_0) via [1280, 1280] @ [1280, 256] s8->s32
       MXU matmuls + VMEM int32/float32 limb reduction (no boolean masks spilled to HBM).
    2. Round sums s(t) = sum_h f'_t(h) g'_t(h) for t in {0, 1, 2} accumulated across the 9 unreduced
       polynomial convolution degrees k = j + l in {0..8} via [256, 256] @ [256, 256] MXU Gram products
       (32 groups x 8 byte limbs = 256), split into 16-bit (glo, ghi) halves so int32 never overflows.
"""
import functools

import jax
import jax.numpy as jnp
import numpy as np
from jax.experimental import pallas as pl
from jax.experimental.pallas import tpu as pltpu

from .common import carry, reduce_limbs
from .rns_ntt import bal_digits

P61 = (1 << 61) - (1 << 54) + 1
DEG_EXT = 5
NL61 = 8
D_LIMBS = DEG_EXT * NL61   # 40 byte limbs per Fp61Ext5 element
G = 32                     # four 8-group tiles -> 32 * 40 = 1280 = 10 * 128 = 5 * 256 (100% MXU edge fill)
LW = 256
N_CONV = 2 * DEG_EXT - 1   # 9 unreduced convolution degrees (0..8) before X^5 = X + 5


def ext5_mul(a, b):
    """Exact multiplication in GF(P61)[X] / (X^5 - X - 5) on Python ints."""
    t = [0] * 9
    for i in range(5):
        for j in range(5):
            t[i + j] += a[i] * b[j]
    return [
        (t[0] + 5 * t[5]) % P61,
        (t[1] + t[5] + 5 * t[6]) % P61,
        (t[2] + t[6] + 5 * t[7]) % P61,
        (t[3] + t[7] + 5 * t[8]) % P61,
        (t[4] + t[8]) % P61,
    ]


def rmat5(r):
    """5x5 F_p61 matrix R[m][j] such that (r * d)_m = sum_j R[m][j] d_j."""
    cols = [ext5_mul(r, [1 if i == j else 0 for i in range(5)]) for j in range(5)]
    return [[cols[j][m] for j in range(5)] for m in range(5)]


def fold_consts_ext5(r):
    """Build [1280, 1280] block-diagonal int8 fold matrix Wp and [8 c, 160 (m, g), 256] int32 constants."""
    R = rmat5(r)
    Wp = np.zeros((NL61, DEG_EXT, G, DEG_EXT, NL61, G), np.int8)   # [(c, m, g'), (j, a, g)]
    C = np.zeros((NL61, DEG_EXT * G, LW), np.int32)
    for m in range(DEG_EXT):
        tot = 0
        for j in range(DEG_EXT):
            for a in range(NL61):
                v = (R[m][j] * pow(2, 8 * a, P61)) % P61
                tot += v
                for c, dg in enumerate(bal_digits(v)):
                    for g in range(G):
                        Wp[c, m, g, j, a, g] = dg
        for c, byte in enumerate((128 * tot % P61).to_bytes(NL61, "little")):
            C[c, m * G:(m + 1) * G, :] = byte
    return np.ascontiguousarray(Wp.reshape(G * D_LIMBS, G * D_LIMBS)), np.ascontiguousarray(C)


def _submod_limbs61(x1, x0):
    """x1, x0: int8 [8 c, ...] offset-128 canonical mod P61 -> int8 [8 c, ...] offset-128 of (x1 - x0) mod P61.
    Pure int32 VPU carry/select, zero 64-bit types."""
    pb = list(P61.to_bytes(NL61, "little"))
    # (u1 - u0) + P61 = (x1 - x0) + P61 in (0, 2 * P61):
    d = [(x1[c].astype(jnp.int32) - x0[c].astype(jnp.int32)) + pb[c] for c in range(NL61)]
    L, h = carry(d)
    S, hs = carry([L[c] - pb[c] for c in range(NL61)])
    ge = (h + hs) >= 0
    return [jnp.where(ge, S[c], L[c]) - 128 for c in range(NL61)]


def _two_minus_limbs61(x1, x0):
    """2 * x1 - x0 mod P61 on offset-128 byte planes [8 c, ...], pure int32 VPU."""
    pb = list(P61.to_bytes(NL61, "little"))
    # 2 * (x1 + 128) - (x0 + 128) + P61 = 2 * x1 - x0 + 128 + P61 -> subtract 128:
    d = [2 * (x1[c].astype(jnp.int32) + 128) - (x0[c].astype(jnp.int32) + 128) + pb[c] for c in range(NL61)]
    L, h = carry(d)
    # Subtract P61 once if >= P61, and a second time if >= 2 * P61:
    S1, hs1 = carry([L[c] - pb[c] for c in range(NL61)])
    ge1 = (h + hs1) >= 0
    L = [jnp.where(ge1, S1[c], L[c]) for c in range(NL61)]
    h = jnp.where(ge1, h + hs1, h)
    S2, hs2 = carry([L[c] - pb[c] for c in range(NL61)])
    ge2 = (h + hs2) >= 0
    return jnp.stack([(jnp.where(ge2, S2[c], L[c]) - 128).astype(jnp.int8) for c in range(NL61)], axis=0)


def _fold_tile_ext5(x0, x1, w, cc):
    """x0, x1: int8 [8 a, 5 j, 32 g, 256 lw] offset-128 -> x0 + r * (x1 - x0) mod P61, same shape."""
    diff_planes = _submod_limbs61(x1, x0)  # list of 8 int32 [5 j, 32 g, 256 lw] in [-128, 127]
    # Pack to [(j, a, g) = 1280, 256]:
    d_pack = jnp.stack(diff_planes, axis=1).reshape(G * D_LIMBS, LW).astype(jnp.int8)
    z = jnp.dot(w, d_pack, preferred_element_type=jnp.int32).reshape(NL61, DEG_EXT * G, LW)
    x0_u = [(x0[c].astype(jnp.int32) + 128).reshape(DEG_EXT * G, LW) for c in range(NL61)]
    # Add x0 directly into the unreduced limb sum (|V| / P61 < 2^14 << 2^22) so ONE reduce_limbs suffices!
    L = reduce_limbs([z[c] + cc[c] + x0_u[c] for c in range(NL61)], P61)
    return jnp.stack([(L[c] - 128).astype(jnp.int8).reshape(DEG_EXT, G, LW) for c in range(NL61)], axis=0)


def _coord_planes_256(x):
    """int8 [8 a, 5 j, 32 g, 256 lw] -> list of 5 int8 [256 (g, a), 256 lw] matrices."""
    xt = x.transpose(1, 2, 0, 3).reshape(DEG_EXT, G * NL61, LW)
    return [xt[j] for j in range(DEG_EXT)]


def _round_ext5_kernel(f_ref, g_ref, w_ref, c_ref, fo_ref, go_ref, glo_ref, ghi_ref, s_ref):
    @pl.when(pl.program_id(0) == 0)
    def _():
        glo_ref[...] = jnp.zeros_like(glo_ref)
        ghi_ref[...] = jnp.zeros_like(ghi_ref)
        s_ref[...] = jnp.zeros_like(s_ref)

    w = w_ref[...]
    cc = c_ref[...]
    f = f_ref[...]
    g = g_ref[...]

    f0 = _fold_tile_ext5(f[:, :, 0, 0], f[:, :, 1, 0], w, cc)
    f1 = _fold_tile_ext5(f[:, :, 0, 1], f[:, :, 1, 1], w, cc)
    g0 = _fold_tile_ext5(g[:, :, 0, 0], g[:, :, 1, 0], w, cc)
    g1 = _fold_tile_ext5(g[:, :, 0, 1], g[:, :, 1, 1], w, cc)

    fo_ref[:, :, 0] = f0
    fo_ref[:, :, 1] = f1
    go_ref[:, :, 0] = g0
    go_ref[:, :, 1] = g1

    f2 = _two_minus_limbs61(f1, f0)
    g2 = _two_minus_limbs61(g1, g0)
    z256 = jnp.zeros((G * NL61,), jnp.int32)

    for t, (at, bt) in enumerate(((f0, g0), (f1, g1), (f2, g2))):
        A = _coord_planes_256(at)   # 5 x [256, 256]
        B = _coord_planes_256(bt)   # 5 x [256, 256]
        convs = [None] * N_CONV
        for j in range(DEG_EXT):
            for l in range(DEG_EXT):
                gm = jax.lax.dot_general(A[j], B[l], (((1,), (1,)), ((), ())), preferred_element_type=jnp.int32)
                convs[j + l] = gm if convs[j + l] is None else convs[j + l] + gm
        for k in range(N_CONV):
            glo_ref[t, k] = glo_ref[t, k] + (convs[k] & 0xFFFF)
            ghi_ref[t, k] = ghi_ref[t, k] + (convs[k] >> 16)
        sa = jnp.stack([A[j].astype(jnp.int32).sum(axis=1) for j in range(DEG_EXT)] + [z256] * 3, axis=0)
        sb = jnp.stack([B[j].astype(jnp.int32).sum(axis=1) for j in range(DEG_EXT)] + [z256] * 3, axis=0)
        s_ref[t, 0] = s_ref[t, 0] + sa
        s_ref[t, 1] = s_ref[t, 1] + sb


def round_ext5_pallas(interpret=False):
    def f(fz, gz, Wp, C):
        """fz, gz: int8 [8, 5, 2, 2, R, 256] offset-128 byte limbs;
        returns f', g' int8 [8, 5, 2, R, 256], Gram lo/hi int32 [3, 9, 256, 256], row sums int32 [3, 2, 8, 256]."""
        R = fz.shape[4]
        tab = lambda: pl.BlockSpec((NL61, DEG_EXT, 2, 2, G, LW), lambda i: (0, 0, 0, 0, i, 0))
        out = lambda: pl.BlockSpec((NL61, DEG_EXT, 2, G, LW), lambda i: (0, 0, 0, i, 0))
        acc = lambda shp: pl.BlockSpec(shp, lambda i: (0,) * len(shp))
        return pl.pallas_call(
            _round_ext5_kernel,
            out_shape=(
                jax.ShapeDtypeStruct((NL61, DEG_EXT, 2, R, LW), jnp.int8),
                jax.ShapeDtypeStruct((NL61, DEG_EXT, 2, R, LW), jnp.int8),
                jax.ShapeDtypeStruct((3, N_CONV, 256, 256), jnp.int32),
                jax.ShapeDtypeStruct((3, N_CONV, 256, 256), jnp.int32),
                jax.ShapeDtypeStruct((3, 2, 8, 256), jnp.int32),
            ),
            grid=(R // G,),
            in_specs=[tab(), tab(), acc((G * D_LIMBS, G * D_LIMBS)), acc((NL61, DEG_EXT * G, LW))],
            out_specs=(out(), out(), acc((3, N_CONV, 256, 256)), acc((3, N_CONV, 256, 256)), acc((3, 2, 8, 256))),
            compiler_params=pltpu.CompilerParams(dimension_semantics=("arbitrary",), vmem_limit_bytes=96 * 2**20),
            interpret=interpret,
        )(fz, gz, Wp, C)

    return f


def round_ext5_xla(fz, gz, Wp, C):
    """Pure-XLA formulation of the exact same Fp61Ext5 fold + Gram algorithm for StableHLO bound counting."""
    R = fz.shape[4]
    steps = R // G

    def fold_all(x0, x1):
        # x0, x1: [8, 5, R, LW] -> [steps, 8, 5, G, LW]
        x0s = x0.transpose(2, 0, 1, 3).reshape(steps, G, NL61, DEG_EXT, LW).transpose(2, 3, 1, 0, 4)
        x1s = x1.transpose(2, 0, 1, 3).reshape(steps, G, NL61, DEG_EXT, LW).transpose(2, 3, 1, 0, 4)
        diff = _submod_limbs61(x1s, x0s)  # 8 x [5, G, steps, LW]
        d_pack = jnp.stack(diff, axis=1).reshape(G * D_LIMBS, steps * LW).astype(jnp.int8)
        z = jnp.dot(Wp, d_pack, preferred_element_type=jnp.int32).reshape(NL61, DEG_EXT * G, steps, LW)
        x0_u = [(x0s[c].astype(jnp.int32) + 128).reshape(DEG_EXT * G, steps, LW) for c in range(NL61)]
        L = reduce_limbs([z[c] + C[c, :, None, :] + x0_u[c] for c in range(NL61)], P61)
        out = jnp.stack([(L[c] - 128).astype(jnp.int8).reshape(DEG_EXT, G, steps, LW) for c in range(NL61)], axis=0)
        return out.transpose(0, 1, 3, 2, 4).reshape(NL61, DEG_EXT, R, LW)

    f0, f1 = fold_all(fz[:, :, 0, 0], fz[:, :, 1, 0]), fold_all(fz[:, :, 0, 1], fz[:, :, 1, 1])
    g0, g1 = fold_all(gz[:, :, 0, 0], gz[:, :, 1, 0]), fold_all(gz[:, :, 0, 1], gz[:, :, 1, 1])
    f2, g2 = _two_minus_limbs61(f1, f0), _two_minus_limbs61(g1, g0)

    grams, sums = [], []
    for at, bt in ((f0, g0), (f1, g1), (f2, g2)):
        # Reshape [8, 5, R, LW] -> [steps, 5, 256 (g, a), 256 lw]:
        A = at.reshape(NL61, DEG_EXT, steps, G, LW).transpose(2, 1, 3, 0, 4).reshape(steps, DEG_EXT, 256, LW)
        B = bt.reshape(NL61, DEG_EXT, steps, G, LW).transpose(2, 1, 3, 0, 4).reshape(steps, DEG_EXT, 256, LW)
        convs = [None] * N_CONV
        for j in range(DEG_EXT):
            for l in range(DEG_EXT):
                gm = jnp.einsum("sik,sjk->ij", A[:, j], B[:, l], preferred_element_type=jnp.int32)
                convs[j + l] = gm if convs[j + l] is None else convs[j + l] + gm
        grams.append(jnp.stack(convs, axis=0))
        sums.append(jnp.stack([A.astype(jnp.int32).sum(axis=(0, 3)), B.astype(jnp.int32).sum(axis=(0, 3))], axis=0))
    return jnp.stack([f0, f1], axis=2), jnp.stack([g0, g1], axis=2), jnp.stack(grams), jnp.stack(sums)


def combine_ext5_pallas(glo, ghi, S, H):
    """Host combine: (glo, ghi) [3, 9, 256, 256] + row sums S [3, 2, 8, 256] -> s(t) in Fp61Ext5 (Python ints)."""
    glo, ghi, S = (np.asarray(x).astype(np.int64) for x in (glo, ghi, S))
    out = []
    for t in range(3):
        Gt = glo[t] + (ghi[t] << 16)   # [9, 256, 256]
        Sa, Sb = S[t, 0, :DEG_EXT], S[t, 1, :DEG_EXT]   # [5, 256]
        acc = [0] * N_CONV
        # Add cross-offset terms 128 * Sa * 1 + 128 * 1 * Sb + 128^2 * (H / G) per (j, l) pair:
        pair_counts = [0] * N_CONV
        cross = [[np.zeros((G, NL61, NL61), np.int64) for _ in range(DEG_EXT)] for _ in range(DEG_EXT)]
        for j in range(DEG_EXT):
            sa_j = Sa[j].reshape(G, NL61)
            for l in range(DEG_EXT):
                sb_l = Sb[l].reshape(G, NL61)
                pair_counts[j + l] += 1
                cross[j][l] = 128 * sa_j[:, :, None] + 128 * sb_l[:, None, :]

        for k in range(N_CONV):
            gk = Gt[k].reshape(G, NL61, G, NL61)
            diag_sum = np.zeros((NL61, NL61), np.int64)
            for g in range(G):
                diag_sum += gk[g, :, g, :]
            for j in range(DEG_EXT):
                l = k - j
                if 0 <= l < DEG_EXT:
                    diag_sum += cross[j][l].sum(axis=0)
            diag_sum += pair_counts[k] * 128 * 128 * H
            tot_k = 0
            for a in range(NL61):
                for b in range(NL61):
                    tot_k += int(diag_sum[a, b]) << (8 * (a + b))
            acc[k] = tot_k % P61

        out.append([
            (acc[0] + 5 * acc[5]) % P61,
            (acc[1] + acc[5] + 5 * acc[6]) % P61,
            (acc[2] + acc[6] + 5 * acc[7]) % P61,
            (acc[3] + acc[7] + 5 * acc[8]) % P61,
            (acc[4] + acc[8]) % P61,
        ])
    return out


def _u64_to_offset_limbs(raw):
    """uint64 [5, ..., R, LW] (< P61) -> int8 [8, 5, ..., R, LW] offset-128 byte limbs."""
    planes = [(((raw >> np.uint64(8 * c)) & np.uint64(255)).astype(np.int16) - 128).astype(np.int8)
              for c in range(NL61)]
    return np.ascontiguousarray(np.stack(planes, axis=0))


def _sample_fp61(rng, shape):
    """Uniform sample in [0, P61) using rejection-free 60-bit + high-bit cap (< P61)."""
    lo = rng.integers(0, 1 << 32, shape, dtype=np.uint64)
    hi = rng.integers(0, P61 >> 32, shape, dtype=np.uint64)
    return (hi << np.uint64(32)) | lo


def inputs(rng, H):
    R = H // LW
    f_raw = _sample_fp61(rng, (DEG_EXT, 2, 2, R, LW))
    g_raw = _sample_fp61(rng, (DEG_EXT, 2, 2, R, LW))
    r = [int(v) for v in _sample_fp61(rng, (DEG_EXT,))]
    Wp, C = fold_consts_ext5(r)
    return (_u64_to_offset_limbs(f_raw), _u64_to_offset_limbs(g_raw), Wp, C), dict(f=f_raw, g=g_raw, r=r)


def ref(rd, H, sample=None):
    """Exact Python-int reference for folded Fp61Ext5 tables (on `sample` columns) and round sums s(0..2)."""
    f = rd["f"].reshape(DEG_EXT, 2, 2, H)
    g = rd["g"].reshape(DEG_EXT, 2, 2, H)
    r = rd["r"]
    cols = range(H) if sample is None else sample
    fp_out = np.zeros((DEG_EXT, 2, len(cols)), np.uint64)
    gp_out = np.zeros((DEG_EXT, 2, len(cols)), np.uint64)
    s = [[0] * DEG_EXT for _ in range(3)]
    for ci, h in enumerate(cols):
        vals = {}
        for name, arr, dst in (("f", f, fp_out), ("g", g, gp_out)):
            for b in range(2):
                x0 = [int(arr[j, 0, b, h]) for j in range(DEG_EXT)]
                x1 = [int(arr[j, 1, b, h]) for j in range(DEG_EXT)]
                diff = [(x1[j] - x0[j]) % P61 for j in range(DEG_EXT)]
                prod = ext5_mul(r, diff)
                y = [(x0[j] + prod[j]) % P61 for j in range(DEG_EXT)]
                dst[:, b, ci] = y
                vals[(name, b)] = y
        for t in range(3):
            ft = [((1 - t) * vals[("f", 0)][j] + t * vals[("f", 1)][j]) % P61 for j in range(DEG_EXT)]
            gt = [((1 - t) * vals[("g", 0)][j] + t * vals[("g", 1)][j]) % P61 for j in range(DEG_EXT)]
            p_fg = ext5_mul(ft, gt)
            s[t] = [(s[t][j] + p_fg[j]) % P61 for j in range(DEG_EXT)]
    return _u64_to_offset_limbs(fp_out), _u64_to_offset_limbs(gp_out), s


def impl(H, interpret=False, **kw):
    return round_ext5_pallas(interpret=interpret)


def count(H):
    R = H // LW
    return round_ext5_xla, [
        ((NL61, DEG_EXT, 2, 2, R, LW), jnp.int8),
        ((NL61, DEG_EXT, 2, 2, R, LW), jnp.int8),
        ((G * D_LIMBS, G * D_LIMBS), jnp.int8),
        ((NL61, DEG_EXT * G, LW), jnp.int32),
    ]


def arg_specs(H):
    R = H // LW
    return [
        ((NL61, DEG_EXT, 2, 2, R, LW), jnp.int8),
        ((NL61, DEG_EXT, 2, 2, R, LW), jnp.int8),
        ((G * D_LIMBS, G * D_LIMBS), jnp.int8),
        ((NL61, DEG_EXT * G, LW), jnp.int32),
    ]


def sums_ext5_exact(rd, H):
    """Chunked exact Python-int / object round sums over all H columns for large H."""
    f = rd["f"].reshape(DEG_EXT, 2, 2, H).astype(object)
    g = rd["g"].reshape(DEG_EXT, 2, 2, H).astype(object)
    r = rd["r"]

    def emul_vec(a, b):
        t = [0] * 9
        for i in range(5):
            for j in range(5):
                t[i + j] = t[i + j] + (a[i] * b[j]) % P61
        return [
            (t[0] + 5 * t[5]) % P61,
            (t[1] + t[5] + 5 * t[6]) % P61,
            (t[2] + t[6] + 5 * t[7]) % P61,
            (t[3] + t[7] + 5 * t[8]) % P61,
            (t[4] + t[8]) % P61,
        ]

    s = [[0] * DEG_EXT for _ in range(3)]
    ck = 16384
    for c0 in range(0, H, ck):
        fc, gc = f[:, :, :, c0:c0 + ck], g[:, :, :, c0:c0 + ck]
        f0 = [(fc[j, 0, 0] + emul_vec(r, [(fc[k, 1, 0] - fc[k, 0, 0]) % P61 for k in range(5)])[j]) % P61
              for j in range(5)]
        f1 = [(fc[j, 0, 1] + emul_vec(r, [(fc[k, 1, 1] - fc[k, 0, 1]) % P61 for k in range(5)])[j]) % P61
              for j in range(5)]
        g0 = [(gc[j, 0, 0] + emul_vec(r, [(gc[k, 1, 0] - gc[k, 0, 0]) % P61 for k in range(5)])[j]) % P61
              for j in range(5)]
        g1 = [(gc[j, 0, 1] + emul_vec(r, [(gc[k, 1, 1] - gc[k, 0, 1]) % P61 for k in range(5)])[j]) % P61
              for j in range(5)]
        f2 = [(2 * f1[j] - f0[j]) % P61 for j in range(5)]
        g2 = [(2 * g1[j] - g0[j]) % P61 for j in range(5)]
        for t_idx, (ft, gt) in enumerate(((f0, g0), (f1, g1), (f2, g2))):
            prod = emul_vec(ft, gt)
            for j in range(5):
                s[t_idx][j] = (s[t_idx][j] + int(np.sum(prod[j]))) % P61
    return s


def prepare(rng, H, sample_cols=1024):
    args, rd = inputs(rng, H)
    cols = sorted(rng.choice(H, min(H, sample_cols), replace=False).tolist()) if H > sample_cols else list(range(H))
    efp, egp, _ = ref(rd, H, sample=cols)
    es = sums_ext5_exact(rd, H)

    def check(o):
        fo, go, glo, ghi, S = o
        fo_c = np.asarray(fo).reshape(NL61, DEG_EXT, 2, H)[:, :, :, cols]
        go_c = np.asarray(go).reshape(NL61, DEG_EXT, 2, H)[:, :, :, cols]
        ok_fold = bool((fo_c == efp).all() and (go_c == egp).all())
        got_s = combine_ext5_pallas(glo, ghi, S, H)
        return bool(ok_fold and got_s == es)

    return args, check


KERNELS = [dict(
    name="sumcheck_fp61_ext5",
    module=__name__,
    cfgs={
        "mac": dict(H=2**14),        # 64 rows of LW=256: 2 grid steps of G=32
        "H2p20": dict(H=2**20),      # 2^22 evaluations per Fp61Ext5 table (640 MiB read, 320 MiB written)
    },
    inputs=inputs, ref=ref, impl=impl, count=count, arg_specs=arg_specs, prepare=prepare,
)]
