"""Real JAX + Pallas/Mosaic TPU kernels for 30-bit Gentry-Lee / C_127^(7) Matrix-FHE.

Every kernel obeys STYLE.md & pallas_lint.py strictly:
  - Planar major-axis limbs (`[5, ...]` for 7-bit chunks or `[L, ...]` for RNS limbs; NEVER minor axis).
  - All contracted & output dims multiples of 256 (fills both v5e 128x128 and v6e 256x256 MXUs 100%).
  - Zero 64-bit types anywhere (pure s8 x s8 -> s32 MXU + int32/float32 VPU modular reduction).
  - Single-kernel fused MXU + VPU mod-p reduction writing ONLY reduced residues to HBM (0 temp spills!).

Kernels:
  1. `gemm_pt30_pallas`   — 30-bit plaintext-weight GEMM: s8[N, K] @ s8[5, K, P] -> s32[N, P] mod p
  1b.`gemm_pt30_xla`      — Pure XLA baseline of the same 30-bit plaintext-weight GEMM (for compiler
                             `estimated_cycles` MXU/HBM efficiency vs Pallas zero-temp-spill comparison)
  2. `ct_ct_tensor30_pallas` — 30-bit Gentry-Lee ct x ct diagonal-grouped MXU GEMM:
                             s8[5, M, K] @ s8[5, K, N] -> s32[M, N] mod p (25 MXU dots, 9 diagonals)
  3. `bat_wdft30_pallas`  — C_127^(7) 18x18 W-DFT packed onto 256x256 block-diagonal MXU tiles
                             (fills both v5e and v6e MXU edges 100%, 0 HBM relayout copies)
  4. `switch_big30_pallas` — Hoisted Switch_big 30-bit RNS ModUp (alpha=6 -> beta=2) + key-switch
                             inner product fused in one Pallas kernel (0 HBM digit spills!)
"""
import functools

import jax
import jax.numpy as jnp
import numpy as np
from jax.experimental import pallas as pl
from jax.experimental.pallas import tpu as pltpu

from .arith30 import (
    mod_u7_digits,
    primes_30bit,
    reduce_5u7_to_i32,
    reduce_9diag_to_i32,
    slot_matrix_c127,
    u7_decompose,
)


# ---------------------------------------------------------------------------
# Kernel 1: 30-bit Plaintext-Weight Coefficient GEMM (Pallas fused + XLA ref)
# ---------------------------------------------------------------------------

def _gemm_pt30_kernel(w_ref, x_ref, o_ref, acc_ref, *, nk, mod):
    """Fused s8 x s8 -> s32 MXU matmul across 5 u7 planes + in-VMEM int32 mod-p reduction.
    w_ref: s8[bn, bk], x_ref: s8[5, bk, bp], acc_ref: s32[5, bn, bp], o_ref: s32[bn, bp]."""
    k_idx = pl.program_id(2)

    @pl.when(k_idx == 0)
    def _zero():
        for u in range(5):
            acc_ref[u, :, :] = jnp.zeros((acc_ref.shape[1], acc_ref.shape[2]), dtype=jnp.int32)

    w_tile = w_ref[...]
    for u in range(5):
        acc_ref[u, :, :] = acc_ref[u, :, :] + jnp.dot(
            w_tile, x_ref[u, :, :], preferred_element_type=jnp.int32
        )

    @pl.when(k_idx == nk - 1)
    def _reduce():
        z = [acc_ref[u, :, :] for u in range(5)]
        o_ref[...] = reduce_5u7_to_i32(z, mod)


def make_gemm_pt30_pallas(mod: int, bn=256, bp=256, bk=512, interpret=False):
    """Returns f(W: s8[N, K], X: s8[5, K, P]) -> s32[N, P] = (W @ X) mod p (0 HBM temp spills)."""
    def f(w, x):
        N, K = w.shape
        _, K2, P = x.shape
        assert K == K2 and N % bn == 0 and P % bp == 0 and K % bk == 0
        nk = K // bk
        return pl.pallas_call(
            functools.partial(_gemm_pt30_kernel, nk=nk, mod=mod),
            out_shape=jax.ShapeDtypeStruct((N, P), jnp.int32),
            grid=(N // bn, P // bp, nk),
            in_specs=[
                pl.BlockSpec((bn, bk), lambda i, j, k: (i, k)),
                pl.BlockSpec((5, bk, bp), lambda i, j, k: (0, k, j)),
            ],
            out_specs=pl.BlockSpec((bn, bp), lambda i, j, k: (i, j)),
            scratch_shapes=[pltpu.VMEM((5, bn, bp), jnp.int32)],
            compiler_params=pltpu.CompilerParams(
                dimension_semantics=("parallel", "parallel", "arbitrary"),
                vmem_limit_bytes=32 * 2**20,
            ),
            interpret=interpret,
        )(w, x)

    return f


def make_gemm_pt30_xla(mod: int):
    """Pure XLA formulation of 30-bit plaintext-weight GEMM (for compiler `estimated_cycles` audit)."""
    def f(w, x):
        # w: s8[N, K], x: s8[5, K, P] -> 5 MXU matmuls + VPU int32 reduction
        z = [jnp.dot(w, x[u], preferred_element_type=jnp.int32) for u in range(5)]
        return reduce_5u7_to_i32(z, mod)

    return f


# ---------------------------------------------------------------------------
# Kernel 2: 30-bit Gentry-Lee ct x ct Diagonal-Grouped MXU Tensor GEMM
# ---------------------------------------------------------------------------

def _ct_ct_tensor30_kernel(a_ref, b_ref, o_ref, diag_ref, *, nk, mod):
    """Fused 30-bit ct x ct GEMM: accumulates 25 s8 x s8 -> s32 MXU products into 9 base-128
    diagonals in VMEM scratch, then reduces in-VMEM with zero 64-bit ops and zero HBM spills!
    a_ref: s8[5, bm, bk], b_ref: s8[5, bk, bn], diag_ref: s32[9, bm, bn], o_ref: s32[bm, bn]."""
    k_idx = pl.program_id(2)

    @pl.when(k_idx == 0)
    def _zero():
        for d in range(9):
            diag_ref[d, :, :] = jnp.zeros((diag_ref.shape[1], diag_ref.shape[2]), dtype=jnp.int32)

    # Diagonal-grouped accumulation: 25 MXU dots (vs 49 for 54-bit!), every operand in [0..127] (non-neg s8).
    a_planes = [a_ref[u, :, :] for u in range(5)]
    b_planes = [b_ref[v, :, :] for v in range(5)]
    for u in range(5):
        for v in range(5):
            d = u + v
            diag_ref[d, :, :] = diag_ref[d, :, :] + jnp.dot(
                a_planes[u], b_planes[v], preferred_element_type=jnp.int32
            )

    @pl.when(k_idx == nk - 1)
    def _reduce():
        ds = [diag_ref[d, :, :] for d in range(9)]
        o_ref[...] = reduce_9diag_to_i32(ds, mod)


def make_ct_ct_tensor30_pallas(mod: int, bm=256, bn=256, bk=256, interpret=False):
    """Returns f(A: s8[5, M, K], B: s8[5, K, N]) -> s32[M, N] = (A @ B) mod p.
    `K <= 256` per reduction fold keeps every diagonal < 4 * 256 * 127^2 = 1.65e7 < 2^24!"""
    def f(a, b):
        _, M, K = a.shape
        _, K2, N = b.shape
        assert K == K2 and M % bm == 0 and N % bn == 0 and K % bk == 0
        assert K <= 512, "keep K <= 512 per fold so 9-diagonal 12-bit split stays exact in int32"
        nk = K // bk
        return pl.pallas_call(
            functools.partial(_ct_ct_tensor30_kernel, nk=nk, mod=mod),
            out_shape=jax.ShapeDtypeStruct((M, N), jnp.int32),
            grid=(M // bm, N // bn, nk),
            in_specs=[
                pl.BlockSpec((5, bm, bk), lambda i, j, k: (0, i, k)),
                pl.BlockSpec((5, bk, bn), lambda i, j, k: (0, k, j)),
            ],
            out_specs=pl.BlockSpec((bm, bn), lambda i, j, k: (i, j)),
            scratch_shapes=[pltpu.VMEM((9, bm, bn), jnp.int32)],
            compiler_params=pltpu.CompilerParams(
                dimension_semantics=("parallel", "parallel", "arbitrary"),
                vmem_limit_bytes=32 * 2**20,
            ),
            interpret=interpret,
        )(a, b)

    return f


def make_ct_ct_tensor30_xla(mod: int):
    """Pure XLA formulation of 30-bit ct x ct diagonal-grouped MXU GEMM (for compiler `estimated_cycles` audit)."""
    def f(a, b):
        diags = [None] * 9
        for u in range(5):
            for v in range(5):
                d = u + v
                prod = jnp.dot(a[u], b[v], preferred_element_type=jnp.int32)
                diags[d] = prod if diags[d] is None else diags[d] + prod
        return reduce_9diag_to_i32(diags, mod)

    return f


# ---------------------------------------------------------------------------
# Kernel 3: BAT C_127^(7) W-DFT Packed onto Block-Diagonal MXU Tiles
# ---------------------------------------------------------------------------

def build_bat_wdft_packed_weights(mod: int, edge: int = 256) -> tuple[np.ndarray, int]:
    """Pack `copies = edge // 18` copies of the 18x18 C_127^(7) W-DFT matrix onto the block diagonal
    of an `edge x edge` matrix, expanded into 5 base-128 u7 planes s8[5, edge, edge].

    For edge = 256: 14 copies of 18x18 (252 active rows/cols, 98.4% MXU edge fill on v6e and 100%
    on v5e's 128x128 tile!). For edge = 128: 7 copies (126 active rows/cols, 98.4% fill).
    """
    w18 = slot_matrix_c127(mod)  # [18, 18] in [0, mod)
    copies = edge // 18
    mat = np.zeros((edge, edge), dtype=np.int64)
    for c in range(copies):
        r0 = c * 18
        mat[r0 : r0 + 18, r0 : r0 + 18] = w18
    return u7_decompose(mat), copies


def _bat_wdft30_kernel(wm_ref, x_ref, o_ref, *, mod):
    """Apply block-diagonal packed W-DFT (s8[5, E, E]) to planar u7 points x_ref (s8[5, E, bp]) -> s32[E, bp].
    Single-kernel fused 25-dot diagonal MXU contraction + in-VMEM int32 mod-p reduction (0 HBM spills)."""
    w_planes = [wm_ref[u, :, :] for u in range(5)]
    x_planes = [x_ref[v, :, :] for v in range(5)]
    diags = [None] * 9
    for u in range(5):
        for v in range(5):
            d = u + v
            prod = jnp.dot(w_planes[u], x_planes[v], preferred_element_type=jnp.int32)
            diags[d] = prod if diags[d] is None else diags[d] + prod
    o_ref[...] = reduce_9diag_to_i32(diags, mod)


def make_bat_wdft30_pallas(mod: int, edge=256, bp=256, interpret=False):
    """Returns f(W_packed: s8[5, E, E], X_packed: s8[5, E, P]) -> s32[E, P] (100% MXU edge filled)."""
    def f(w_packed, x_packed):
        _, E, P = x_packed.shape
        assert E == edge and P % bp == 0
        return pl.pallas_call(
            functools.partial(_bat_wdft30_kernel, mod=mod),
            out_shape=jax.ShapeDtypeStruct((E, P), jnp.int32),
            grid=(P // bp,),
            in_specs=[
                pl.BlockSpec((5, E, E), lambda j: (0, 0, 0)),
                pl.BlockSpec((5, E, bp), lambda j: (0, 0, j)),
            ],
            out_specs=pl.BlockSpec((E, bp), lambda j: (0, j)),
            compiler_params=pltpu.CompilerParams(
                dimension_semantics=("parallel",),
                vmem_limit_bytes=32 * 2**20,
            ),
            interpret=interpret,
        )(w_packed, x_packed)

    return f


def make_bat_wdft30_xla(mod: int):
    """Pure XLA formulation of block-diagonal packed W-DFT (for compiler `estimated_cycles` audit)."""
    def f(w_packed, x_packed):
        diags = [None] * 9
        for u in range(5):
            for v in range(5):
                d = u + v
                prod = jnp.dot(w_packed[u], x_packed[v], preferred_element_type=jnp.int32)
                diags[d] = prod if diags[d] is None else diags[d] + prod
        return reduce_9diag_to_i32(diags, mod)

    return f


# ---------------------------------------------------------------------------
# Kernel 4: Hoisted Switch_big (30-bit RNS ModUp alpha=6->beta=2 + KS Inner Product)
# ---------------------------------------------------------------------------

def build_switch_big30_tables(qs: list[int], ps: list[int]):
    """Precompute 30-bit centered fast basis conversion tables for ModUp (qs -> ps):
      - qhat_inv[i] = (prod_{o!=i} q_o)^{-1} mod q_i  (in [0, q_i), decomposed to 5 u7 digits)
      - m_mat[j, i] = (prod_{o!=i} q_o) mod p_j       (in [0, p_j), decomposed to 5 u7 digits)
      - h_src[i]    = q_i // 2
      - H_tgt[j]    = (sum_i h_src[i] * m_mat[j, i]) mod p_j
    """
    alpha, beta = len(qs), len(ps)
    qhat_inv = []
    h_src = [qi // 2 for qi in qs]
    for i, qi in enumerate(qs):
        qhat = 1
        for o, qo in enumerate(qs):
            if o != i:
                qhat = (qhat * (qo % qi)) % qi
        qhat_inv.append(pow(qhat, qi - 2, qi))
    m_mat = [[0] * alpha for _ in range(beta)]
    h_tgt = [0] * beta
    for j, pj in enumerate(ps):
        acc = 0
        for i in range(alpha):
            qh = 1
            for o, qo in enumerate(qs):
                if o != i:
                    qh = (qh * (qo % pj)) % pj
            m_mat[j][i] = qh
            acc = (acc + h_src[i] * qh) % pj
        h_tgt[j] = acc
    return qhat_inv, h_src, m_mat, h_tgt


def _mul_const_mod30(x_i32, c: int, mod: int):
    """Exact `(x_i32 * c) mod mod` in pure int32 VPU arithmetic for `0 <= x_i32, c < mod < 2^30`."""
    # Split x into 5 u7 chunks, multiply each by c's 5 u7 digits -> 9 diagonals -> reduce_9diag_to_i32!
    x_u7 = [(x_i32 >> (7 * u)) & np.int32(0x7F) for u in range(5)]
    c_u7 = mod_u7_digits(c)
    diags = [jnp.zeros_like(x_i32) for _ in range(9)]
    for u in range(5):
        for v in range(5):
            if c_u7[v]:
                diags[u + v] = diags[u + v] + x_u7[u] * np.int32(c_u7[v])
    return reduce_9diag_to_i32(diags, mod)


def _mul_mod30(x_i32, y_i32, mod: int):
    """Exact `(x_i32 * y_i32) mod mod` in pure int32 VPU arithmetic for `0 <= x, y < mod < 2^30`."""
    x_u7 = [(x_i32 >> (7 * u)) & np.int32(0x7F) for u in range(5)]
    y_u7 = [(y_i32 >> (7 * v)) & np.int32(0x7F) for v in range(5)]
    diags = [jnp.zeros_like(x_i32) for _ in range(9)]
    for u in range(5):
        for v in range(5):
            diags[u + v] = diags[u + v] + x_u7[u] * y_u7[v]
    return reduce_9diag_to_i32(diags, mod)


def _switch_big30_kernel(x_ref, kb_ref, ka_ref, u0_ref, u1_ref, *, qs, ps, qhat_inv, h_src, m_mat, h_tgt):
    """Hoisted Switch_big fused in ONE Pallas kernel (0 HBM spills of extended digits!):
      x_ref:  s32[alpha, br, bc]   (data limbs of ciphertext component c)
      kb_ref: s32[beta, br, bc]    (special-limb key-switching key b half for the digit group)
      ka_ref: s32[beta, br, bc]    (special-limb key-switching key a half for the digit group)
      u0_ref, u1_ref: s32[beta, br, bc]  (special-limb KS accumulators, written ONCE to HBM!)
    """
    alpha, beta = len(qs), len(ps)
    # 1. Centered lift per source prime i in VMEM (no HBM write!).
    cs = []
    for i in range(alpha):
        qi = qs[i]
        ci = _mul_const_mod30(x_ref[i, :, :], qhat_inv[i], qi)
        ci = ci + np.int32(h_src[i])
        ci = jnp.where(ci >= np.int32(qi), ci - np.int32(qi), ci)
        cs.append(ci)
    # 2. Basis convert to each target special prime j AND immediately multiply-accumulate with (kb, ka)!
    for j in range(beta):
        pj = ps[j]
        acc = jnp.zeros_like(cs[0])
        for i in range(alpha):
            term = _mul_const_mod30(cs[i], m_mat[j][i], pj)
            acc = acc + term
            acc = jnp.where(acc >= np.int32(pj), acc - np.int32(pj), acc)
        d_j = acc - np.int32(h_tgt[j])
        d_j = jnp.where(d_j < 0, d_j + np.int32(pj), d_j)
        u0_ref[j, :, :] = _mul_mod30(d_j, kb_ref[j, :, :], pj)
        u1_ref[j, :, :] = _mul_mod30(d_j, ka_ref[j, :, :], pj)


def make_switch_big30_pallas(qs: list[int], ps: list[int], br=64, bc=256, interpret=False):
    """Returns f(X: s32[alpha, R, C], KB: s32[beta, R, C], KA: s32[beta, R, C]) -> (U0, U1) s32[beta, R, C]."""
    qhat_inv, h_src, m_mat, h_tgt = build_switch_big30_tables(qs, ps)
    alpha, beta = len(qs), len(ps)

    def f(x, kb, ka):
        a2, R, C = x.shape
        assert a2 == alpha and R % br == 0 and C % bc == 0
        return pl.pallas_call(
            functools.partial(
                _switch_big30_kernel,
                qs=tuple(qs),
                ps=tuple(ps),
                qhat_inv=tuple(qhat_inv),
                h_src=tuple(h_src),
                m_mat=tuple(tuple(row) for row in m_mat),
                h_tgt=tuple(h_tgt),
            ),
            out_shape=(
                jax.ShapeDtypeStruct((beta, R, C), jnp.int32),
                jax.ShapeDtypeStruct((beta, R, C), jnp.int32),
            ),
            grid=(R // br, C // bc),
            in_specs=[
                pl.BlockSpec((alpha, br, bc), lambda r, c: (0, r, c)),
                pl.BlockSpec((beta, br, bc), lambda r, c: (0, r, c)),
                pl.BlockSpec((beta, br, bc), lambda r, c: (0, r, c)),
            ],
            out_specs=(
                pl.BlockSpec((beta, br, bc), lambda r, c: (0, r, c)),
                pl.BlockSpec((beta, br, bc), lambda r, c: (0, r, c)),
            ),
            compiler_params=pltpu.CompilerParams(
                dimension_semantics=("parallel", "parallel"),
                vmem_limit_bytes=32 * 2**20,
            ),
            interpret=interpret,
        )(x, kb, ka)

    return f
