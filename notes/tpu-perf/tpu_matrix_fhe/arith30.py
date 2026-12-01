"""Exact 30-bit (p < 2^30) pure-int32 / float32-quotient TPU VPU modular arithmetic for Matrix-FHE.

Every prime satisfies p < 2^30 and p = 1 mod (127 * 2n):
  - x + y < 2^31 never overflows signed int32 on TPU VPU.
  - Every canonical residue r in [0, p) splits into 5 unsigned 7-bit chunks in [0, 127],
    which are valid non-negative signed int8 operands for the TPU s8 x s8 -> s32 MXU!
  - Zero 64-bit integer types anywhere (Mosaic rejects u64/s64 multiply).
"""
import jax.numpy as jnp
import numpy as np


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_30bit(n: int, count: int) -> list[int]:
    """Largest `count` distinct primes p < 2^30 with p = 1 mod (127 * 2n)."""
    step = 127 * 2 * n
    v = ((1 << 30) - 1) // step * step + 1
    out = []
    while len(out) < count:
        assert v > step, f"exhausted 30-bit primes mod {step}"
        if is_prime(v):
            out.append(v)
        v -= step
    return out


def slot_matrix_c127(p: int) -> np.ndarray:
    """18 x 18 Gaussian-period W-DFT matrix fwd[l, w] = omega_{(l+w) mod 18} mod p."""
    assert (p - 1) % 127 == 0
    zeta = next(pow(g, (p - 1) // 127, p) for g in range(2, p) if pow(g, (p - 1) // 127, p) != 1)
    h7 = [(1 << i) % 127 for i in range(7)]
    omega = [sum(pow(zeta, (pow(3, k, 127) * h) % 127, p) for h in h7) % p for k in range(18)]
    return np.array([[omega[(l + w) % 18] for w in range(18)] for l in range(18)], dtype=np.int64)


def u7_decompose(arr: np.ndarray) -> np.ndarray:
    """Decompose canonical int32/int64 residues (< 2^30) into planar s8[5, ...] unsigned 7-bit chunks [0..127]."""
    arr_i64 = np.asarray(arr, dtype=np.int64)
    chunks = [((arr_i64 >> (7 * u)) & 0x7F).astype(np.int8) for u in range(5)]
    return np.ascontiguousarray(np.stack(chunks, axis=0))


def u7_recompose(chunks: np.ndarray) -> np.ndarray:
    """Recompose planar s8[5, ...] unsigned 7-bit chunks [0..127] into int64 residues."""
    out = np.zeros(chunks.shape[1:], dtype=np.int64)
    for u in range(5):
        out += chunks[u].astype(np.int64) << (7 * u)
    return out


def mod_u7_digits(val: int) -> list[int]:
    """5 unsigned base-128 digits of `val` (0 <= val < 2^35)."""
    return [(val >> (7 * u)) & 0x7F for u in range(5)]


def carry_b128(limbs: list):
    """Exact base-128 carry propagation on int32 limbs (arithmetic shift right handles negative values)."""
    out = []
    c = 0
    for l in limbs:
        t = l + c
        out.append(t & 127)
        c = t >> 7
    return out, c


def reduce_5u7_to_i32(z: list, mod: int):
    """Reduce V = sum_{u=0}^4 128^u z[u] (mod `mod`) in pure int32 + float32 VPU arithmetic (ZERO 64-bit!).

    Preconditions:
      - `mod < 2^30` (odd prime).
      - `len(z) == 5`, each `z[u]` int32 with `|z[u]| <= 2^30 - 2^24` (fits signed int32 with carry).
      - `|V| / mod < 2^22` so float32 quotient estimate has error <= 1.
    Returns canonical int32 residue in `[0, mod)`.
    """
    assert len(z) == 5 and mod < (1 << 30)
    mb = mod_u7_digits(mod)
    L, h = carry_b128(z)
    # Estimate quotient qhat = floor(V / mod) in float32 using carry h and top 3 base-128 digits (L[4], L[3], L[2]).
    # Precision: top 21+ bits of V are covered; since |V|/mod < 2^22, |qhat - floor(V/mod)| <= 1.
    vf = (
        h.astype(jnp.float32) * np.float32(float(1 << 35))
        + L[4].astype(jnp.float32) * np.float32(float(1 << 28))
        + L[3].astype(jnp.float32) * np.float32(float(1 << 21))
        + L[2].astype(jnp.float32) * np.float32(float(1 << 14))
    )
    qhat = jnp.floor(vf * np.float32(1.0 / float(mod))).astype(jnp.int32)
    # Subtract qhat * mod limbwise in base-128 int32 (|qhat| < 2^22, mb[u] < 128 => |qhat*mb[u]| < 2^29!).
    L2, h2 = carry_b128([L[u] - qhat * np.int32(mb[u]) for u in range(5)] + [h])
    rem_h = L2[5] + (h2 << 7)
    # Recombine the 5-limb signed remainder r = sum_{u=0}^4 128^u L2[u] + 2^35 * rem_h.
    # Because |r| < 2 * mod < 2^31, if rem_h < 0 then r = (low 35 bits) - 2^35 is negative in (-2*mod, 0).
    # Keep limb-based signed correction so we never exceed int32 even transiently!
    neg = rem_h < 0
    A, ha = carry_b128([L2[u] + np.int32(mb[u]) for u in range(5)])
    L3 = [jnp.where(neg, A[u], L2[u]) for u in range(5)]
    rem_h3 = jnp.where(neg, rem_h + ha, rem_h)
    # Second +mod correction in case qhat was +1 too high and remainder was in (-2*mod, -mod).
    neg2 = rem_h3 < 0
    A2, _ = carry_b128([L3[u] + np.int32(mb[u]) for u in range(5)])
    L4 = [jnp.where(neg2, A2[u], L3[u]) for u in range(5)]
    # Now value is guaranteed in [0, 2*mod); pack cleanly into signed int32 (< 2^31 since 2*mod < 2^31!).
    val = L4[0] + (L4[1] << 7) + (L4[2] << 14) + (L4[3] << 21) + (L4[4] << 28)
    # At most two -mod corrections (float32 estimate error <= 1).
    val = jnp.where(val >= np.int32(mod), val - np.int32(mod), val)
    val = jnp.where(val >= np.int32(mod), val - np.int32(mod), val)
    return val


def reduce_9diag_to_i32(d: list, mod: int):
    """Reduce V = sum_{k=0}^8 128^k d[k] (mod `mod`) in pure int32 + float32 VPU arithmetic (ZERO 64-bit!).

    Folds high diagonals d[5..8] (each in [0, 2^25)) via 12-bit splits multiplied by precomputed
    5-digit base-128 constants `(128^k mod p)` and `(128^k * 2^12 mod p)` into z[0..4], then invokes
    `reduce_5u7_to_i32`.
    """
    assert len(d) == 9 and mod < (1 << 30)
    z = [d[u] for u in range(5)]
    for k in range(5, 9):
        dk = d[k]
        lo = dk & np.int32(0xFFF)
        hi = dk >> 12
        r0 = mod_u7_digits(pow(128, k, mod))
        r1 = mod_u7_digits((pow(128, k, mod) * (1 << 12)) % mod)
        for u in range(5):
            if r0[u]:
                z[u] = z[u] + lo * np.int32(r0[u])
            if r1[u]:
                z[u] = z[u] + hi * np.int32(r1[u])
    return reduce_5u7_to_i32(z, mod)


def i32_to_planar_u7(val):
    """Split canonical int32 residue in [0, p) (p < 2^30) into 5 int8 base-128 chunks [0..127]."""
    return [((val >> (7 * u)) & np.int32(0x7F)).astype(jnp.int8) for u in range(5)]
