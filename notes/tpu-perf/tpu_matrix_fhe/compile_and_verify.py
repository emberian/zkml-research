"""Bit-exact `interpret=True` reference verification, `pallas_lint.py` checking, and real deviceless
Google `libtpu` XLA/Mosaic compilation (`v5e:1x1` and `v6e:1x1`) + `inspect_hlo.py` audit for
30-bit Gentry-Lee / C_127^(7) Matrix-FHE kernels.

Usage:
  python -m tpu_matrix_fhe.compile_and_verify [--gens v5e v6e] [--out /tmp/tpu_fhe_out]
"""
import argparse
import json
import pathlib
import sys
import time
import traceback

import jax
import jax.numpy as jnp
import numpy as np
from jax.experimental import topologies
from jax.sharding import SingleDeviceSharding

try:
    from jax.sharding import make_single_device_sharding as _make_sharding
except ImportError:
    _make_sharding = SingleDeviceSharding

# Import sibling tpuperf tooling cleanly
ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tpuperf.hw import GEN
from tpuperf.inspect_hlo import inspect as inspect_hlo
from tpuperf.pallas_lint import lint as pallas_lint

from .arith30 import primes_30bit, slot_matrix_c127, u7_decompose
from .kernels import (
    build_bat_wdft_packed_weights,
    build_switch_big30_tables,
    make_bat_wdft30_pallas,
    make_bat_wdft30_xla,
    make_ct_ct_tensor30_pallas,
    make_ct_ct_tensor30_xla,
    make_gemm_pt30_pallas,
    make_gemm_pt30_xla,
    make_switch_big30_pallas,
)


def verify_bit_exact() -> dict:
    """Bit-exact `interpret=True` verification against arbitrary-precision Python integer references."""
    rng = np.random.default_rng(20261201)
    ps = primes_30bit(n=512, count=8)  # L = 6 data + 2 special, all < 2^30, = 1 mod 127*1024
    p0 = ps[0]
    report = {"primes_30bit_n512": ps, "checks": []}

    # 1. gemm_pt30_pallas + gemm_pt30_xla (including extreme residues 0, p0-1 and weights -128, 127!)
    N, K, P = 256, 512, 256
    x_raw = rng.integers(0, p0, size=(K, P), dtype=np.int64)
    x_raw[0, :] = p0 - 1
    x_raw[1, :] = 0
    w_i8 = rng.integers(-128, 128, size=(N, K), dtype=np.int8)
    w_i8[0, :] = 127
    w_i8[1, :] = -128
    x_u7 = u7_decompose(x_raw)
    want_pt = (w_i8.astype(np.int64) @ x_raw) % p0

    f_pt_pallas = make_gemm_pt30_pallas(p0, bn=256, bp=256, bk=512, interpret=True)
    got_pt_pallas = np.asarray(f_pt_pallas(jnp.asarray(w_i8), jnp.asarray(x_u7)), dtype=np.int64)
    mism_pt_pallas = int(np.count_nonzero(got_pt_pallas != want_pt))
    assert mism_pt_pallas == 0, f"gemm_pt30_pallas mismatch: {mism_pt_pallas}"
    report["checks"].append({"kernel": "gemm_pt30_pallas", "shape": [N, K, P], "mismatches": mism_pt_pallas})

    f_pt_xla = make_gemm_pt30_xla(p0)
    got_pt_xla = np.asarray(f_pt_xla(jnp.asarray(w_i8), jnp.asarray(x_u7)), dtype=np.int64)
    mism_pt_xla = int(np.count_nonzero(got_pt_xla != want_pt))
    assert mism_pt_xla == 0, f"gemm_pt30_xla mismatch: {mism_pt_xla}"
    report["checks"].append({"kernel": "gemm_pt30_xla", "shape": [N, K, P], "mismatches": mism_pt_xla})

    # 2. ct_ct_tensor30_pallas (diagonal-grouped 25 MXU dots -> 9 diagonals -> int32 mod p0)
    M, Kt, Nt = 256, 256, 256
    a_raw = rng.integers(0, p0, size=(M, Kt), dtype=np.int64)
    b_raw = rng.integers(0, p0, size=(Kt, Nt), dtype=np.int64)
    a_raw[0, :] = p0 - 1
    b_raw[:, 0] = p0 - 1
    want_ct = np.empty((M, Nt), dtype=np.int64)
    # Exact Python-int reference on sample rows + numpy object-int exact matmul on full tile
    want_ct = (a_raw.astype(object) @ b_raw.astype(object)) % p0
    want_ct = want_ct.astype(np.int64)
    f_ct = make_ct_ct_tensor30_pallas(p0, bm=256, bn=256, bk=256, interpret=True)
    got_ct = np.asarray(f_ct(jnp.asarray(u7_decompose(a_raw)), jnp.asarray(u7_decompose(b_raw))), dtype=np.int64)
    mism_ct = int(np.count_nonzero(got_ct != want_ct))
    assert mism_ct == 0, f"ct_ct_tensor30_pallas mismatch: {mism_ct}"
    report["checks"].append({"kernel": "ct_ct_tensor30_pallas", "shape": [M, Kt, Nt], "mismatches": mism_ct})

    f_ct_xla = make_ct_ct_tensor30_xla(p0)
    got_ct_xla = np.asarray(f_ct_xla(jnp.asarray(u7_decompose(a_raw)), jnp.asarray(u7_decompose(b_raw))), dtype=np.int64)
    mism_ct_xla = int(np.count_nonzero(got_ct_xla != want_ct))
    assert mism_ct_xla == 0, f"ct_ct_tensor30_xla mismatch: {mism_ct_xla}"
    report["checks"].append({"kernel": "ct_ct_tensor30_xla", "shape": [M, Kt, Nt], "mismatches": mism_ct_xla})

    # 3. bat_wdft30_pallas + bat_wdft30_xla (14 copies of 18x18 C_127^(7) W-DFT packed onto 256x256 MXU)
    edge, Pw = 256, 256
    w_packed, copies = build_bat_wdft_packed_weights(p0, edge=edge)
    x_w = np.zeros((edge, Pw), dtype=np.int64)
    x_w[: copies * 18, :] = rng.integers(0, p0, size=(copies * 18, Pw), dtype=np.int64)
    w18 = slot_matrix_c127(p0)
    want_w = np.zeros((edge, Pw), dtype=np.int64)
    for c in range(copies):
        r0 = c * 18
        want_w[r0 : r0 + 18, :] = (w18.astype(object) @ x_w[r0 : r0 + 18, :].astype(object) % p0).astype(np.int64)
    f_w = make_bat_wdft30_pallas(p0, edge=edge, bp=256, interpret=True)
    got_w = np.asarray(f_w(jnp.asarray(w_packed), jnp.asarray(u7_decompose(x_w))), dtype=np.int64)
    mism_w = int(np.count_nonzero(got_w != want_w))
    assert mism_w == 0, f"bat_wdft30_pallas mismatch: {mism_w}"
    report["checks"].append({"kernel": "bat_wdft30_pallas", "edge": edge, "copies": copies, "mismatches": mism_w})

    f_w_xla = make_bat_wdft30_xla(p0)
    got_w_xla = np.asarray(f_w_xla(jnp.asarray(w_packed), jnp.asarray(u7_decompose(x_w))), dtype=np.int64)
    mism_w_xla = int(np.count_nonzero(got_w_xla != want_w))
    assert mism_w_xla == 0, f"bat_wdft30_xla mismatch: {mism_w_xla}"
    report["checks"].append({"kernel": "bat_wdft30_xla", "edge": edge, "copies": copies, "mismatches": mism_w_xla})

    # 4. switch_big30_pallas (Hoisted ModUp 6->2 + KS inner product)
    qs, sp = ps[:6], ps[6:8]
    R, C = 64, 256
    x_sw = np.stack([rng.integers(0, qi, size=(R, C), dtype=np.int32) for qi in qs], axis=0)
    kb_sw = np.stack([rng.integers(0, pj, size=(R, C), dtype=np.int32) for pj in sp], axis=0)
    ka_sw = np.stack([rng.integers(0, pj, size=(R, C), dtype=np.int32) for pj in sp], axis=0)
    qhat_inv, h_src, m_mat, h_tgt = build_switch_big30_tables(qs, sp)
    # Exact Python-int reference
    want_u0 = np.zeros((2, R, C), dtype=np.int64)
    want_u1 = np.zeros((2, R, C), dtype=np.int64)
    cs_ref = [((x_sw[i].astype(np.int64) * qhat_inv[i]) % qs[i] + h_src[i]) % qs[i] for i in range(6)]
    for j, pj in enumerate(sp):
        acc = np.zeros((R, C), dtype=np.int64)
        for i in range(6):
            acc = (acc + cs_ref[i] * m_mat[j][i]) % pj
        dj = (acc - h_tgt[j]) % pj
        want_u0[j] = (dj * kb_sw[j].astype(np.int64)) % pj
        want_u1[j] = (dj * ka_sw[j].astype(np.int64)) % pj
    f_sw = make_switch_big30_pallas(qs, sp, br=64, bc=256, interpret=True)
    got_u0, got_u1 = f_sw(jnp.asarray(x_sw), jnp.asarray(kb_sw), jnp.asarray(ka_sw))
    mism_sw = int(
        np.count_nonzero(np.asarray(got_u0, dtype=np.int64) != want_u0)
        + np.count_nonzero(np.asarray(got_u1, dtype=np.int64) != want_u1)
    )
    assert mism_sw == 0, f"switch_big30_pallas mismatch: {mism_sw}"
    report["checks"].append({"kernel": "switch_big30_pallas", "alpha": 6, "beta": 2, "mismatches": mism_sw})

    return report


def compile_suite(gens: list[str], outdir: pathlib.Path) -> list[dict]:
    """Compile all 30-bit Matrix-FHE kernels against real deviceless `libtpu` topologies (`v5e`, `v6e`)."""
    (outdir / "hlo").mkdir(parents=True, exist_ok=True)
    ps = primes_30bit(n=512, count=8)
    p0, qs, sp = ps[0], ps[:6], ps[6:8]

    # Production 30-bit C_127^(7) Matrix-FHE workloads (all dims multiples of 256):
    #   - gemm_pt30: 5120 x 5120 public int8 GEMM over 9216 token slots (padded to 5120 x 5120 x 9216)
    #   - ct_ct_tensor30: 2n x K1 x 2n = 1024 x 512 x 1024 per (prime, W-slot)
    #   - bat_wdft30: 14 packed 18x18 W-DFTs across 4096 points (256 x 4096)
    #   - switch_big30: alpha=6 -> beta=2 hoisted ModUp + KS IP over 256 x 4096 (= 1M residues)
    workloads = [
        dict(
            name="gemm_pt30_pallas",
            cfg="N5120_K5120_P9216",
            fn=make_gemm_pt30_pallas(p0, bn=256, bp=256, bk=512, interpret=False),
            specs=[((5120, 5120), jnp.int8), ((5, 5120, 9216), jnp.int8)],
            ideal_mxu_ops=2 * 5 * 5120 * 5120 * 9216,
            ideal_hbm_bytes=5120 * 5120 * 1 + 5 * 5120 * 9216 * 1 + 5120 * 9216 * 4,
        ),
        dict(
            name="gemm_pt30_xla",
            cfg="N5120_K5120_P9216",
            fn=make_gemm_pt30_xla(p0),
            specs=[((5120, 5120), jnp.int8), ((5, 5120, 9216), jnp.int8)],
            ideal_mxu_ops=2 * 5 * 5120 * 5120 * 9216,
            ideal_hbm_bytes=5120 * 5120 * 1 + 5 * 5120 * 9216 * 1 + 5120 * 9216 * 4,
        ),
        dict(
            name="ct_ct_tensor30_pallas",
            cfg="M1024_K256_N1024",
            fn=make_ct_ct_tensor30_pallas(p0, bm=256, bn=256, bk=256, interpret=False),
            specs=[((5, 1024, 256), jnp.int8), ((5, 256, 1024), jnp.int8)],
            ideal_mxu_ops=2 * 25 * 1024 * 256 * 1024,
            ideal_hbm_bytes=5 * 1024 * 256 + 5 * 256 * 1024 + 1024 * 1024 * 4,
        ),
        dict(
            name="ct_ct_tensor30_xla",
            cfg="M1024_K256_N1024",
            fn=make_ct_ct_tensor30_xla(p0),
            specs=[((5, 1024, 256), jnp.int8), ((5, 256, 1024), jnp.int8)],
            ideal_mxu_ops=2 * 25 * 1024 * 256 * 1024,
            ideal_hbm_bytes=5 * 1024 * 256 + 5 * 256 * 1024 + 1024 * 1024 * 4,
        ),
        dict(
            name="bat_wdft30_pallas",
            cfg="E256_P4096",
            fn=make_bat_wdft30_pallas(p0, edge=256, bp=256, interpret=False),
            specs=[((5, 256, 256), jnp.int8), ((5, 256, 4096), jnp.int8)],
            ideal_mxu_ops=2 * 25 * 256 * 256 * 4096,
            ideal_hbm_bytes=5 * 256 * 256 + 5 * 256 * 4096 + 256 * 4096 * 4,
        ),
        dict(
            name="bat_wdft30_xla",
            cfg="E256_P4096",
            fn=make_bat_wdft30_xla(p0),
            specs=[((5, 256, 256), jnp.int8), ((5, 256, 4096), jnp.int8)],
            ideal_mxu_ops=2 * 25 * 256 * 256 * 4096,
            ideal_hbm_bytes=5 * 256 * 256 + 5 * 256 * 4096 + 256 * 4096 * 4,
        ),
        dict(
            name="switch_big30_pallas",
            cfg="A6_B2_R256_C4096",
            fn=make_switch_big30_pallas(qs, sp, br=64, bc=256, interpret=False),
            specs=[((6, 256, 4096), jnp.int32), ((2, 256, 4096), jnp.int32), ((2, 256, 4096), jnp.int32)],
            ideal_mxu_ops=0,
            ideal_hbm_bytes=(6 + 2 + 2 + 2 + 2) * 256 * 4096 * 4,
        ),
    ]

    rows = []
    for gen in gens:
        g = GEN[gen]
        edge = g["mxu"][0]
        dev = topologies.get_topology_desc(platform="tpu", topology_name=g["topology"]).devices[0]
        shd = _make_sharding(dev)
        for wl in workloads:
            row = dict(
                kernel=wl["name"],
                cfg=wl["cfg"],
                gen=gen,
                topology=g["topology"],
                ideal_mxu_ops=wl["ideal_mxu_ops"],
                ideal_hbm_bytes=wl["ideal_hbm_bytes"],
                bound_mxu_us=round(wl["ideal_mxu_ops"] / g["int8"] * 1e6, 2) if wl["ideal_mxu_ops"] else 0.0,
                bound_hbm_us=round(wl["ideal_hbm_bytes"] / g["hbm_bw"] * 1e6, 2),
            )
            row["bound_us"] = round(max(row["bound_mxu_us"], row["bound_hbm_us"]), 2)
            args = [jax.ShapeDtypeStruct(s, d, sharding=shd) for s, d in wl["specs"]]
            try:
                row["lint"] = pallas_lint(
                    wl["fn"], *[jax.ShapeDtypeStruct(s, d) for s, d in wl["specs"]], mxu_edge=edge, gen=gen
                )
            except Exception as e:
                row["lint"] = [{"error": repr(e)[:300]}]
            t0 = time.time()
            try:
                compiled = jax.jit(wl["fn"]).lower(*args).compile()
            except Exception:
                row["compile_error"] = traceback.format_exc()[-2000:]
                rows.append(row)
                print(f"[ERROR] {gen} {wl['name']}: {row['compile_error'].splitlines()[-1]}", flush=True)
                continue
            row["compile_s"] = round(time.time() - t0, 2)
            hlo_txt = compiled.as_text()
            (outdir / "hlo" / f"{wl['name']}.{wl['cfg']}.{gen}.hlo.txt").write_text(hlo_txt)
            ca = compiled.cost_analysis()
            ca = ca[0] if isinstance(ca, list) else ca
            row["cost_analysis"] = {k: ca.get(k) for k in ("flops", "bytes accessed", "optimal_seconds")}
            ma = compiled.memory_analysis()
            row["memory"] = {
                a: int(getattr(ma, a))
                for a in (
                    "argument_size_in_bytes",
                    "output_size_in_bytes",
                    "temp_size_in_bytes",
                    "generated_code_size_in_bytes",
                )
            }
            hbm_total = (
                row["memory"]["argument_size_in_bytes"]
                + row["memory"]["output_size_in_bytes"]
                + row["memory"]["temp_size_in_bytes"]
            )
            row["fits_hbm"] = hbm_total <= g["hbm_bytes"]
            ins = inspect_hlo(hlo_txt, mxu_edge=edge)
            row["inspect"] = {
                k: ins[k]
                for k in (
                    "summary",
                    "compiler_estimate_covers_mosaic",
                    "est_cycles_entry",
                    "scoped_vmem_max",
                    "async_prefetch",
                    "n_instructions",
                )
            }
            if ins["est_cycles_entry"] and ins["compiler_estimate_covers_mosaic"]:
                est_us = ins["est_cycles_entry"] / g["clock_hz"] * 1e6
                row["compiler_est_us"] = round(est_us, 2)
                row["bound_over_est"] = round(row["bound_us"] / est_us, 4) if est_us > 0 else None
            else:
                row["compiler_est_us"] = None
            rows.append(row)
            lint_issues = [iss for lr in row["lint"] for iss in lr.get("issues", [])]
            print(
                f"{gen:3s} {wl['name']:22s} bound={row['bound_us']:8.1f} us  "
                f"temp_HBM={row['memory']['temp_size_in_bytes']:10d} B  "
                f"code={row['memory']['generated_code_size_in_bytes']:7d} B  "
                f"est_us={str(row['compiler_est_us']):>9s}  "
                f"lint_issues={len(lint_issues)}  summary={row['inspect']['summary']}",
                flush=True,
            )
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--gens", nargs="*", default=["v5e", "v6e"])
    ap.add_argument("--out", default="/tmp/tpu_matrix_fhe_out")
    ap.add_argument("--skip-interpret", action="store_true")
    a = ap.parse_args()
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    result = {
        "jax_version": jax.__version__,
        "gens": a.gens,
        "provenance": {
            "mode": "deviceless_libtpu_aot_compile",
            "hardware_timing": False,
            "note": (
                "All memory, code-size, VMEM, HLO, and estimated_cycles fields come directly from "
                "real deviceless Google libtpu AOT compilation (not TPU hardware execution). "
                "Mosaic tpu_custom_call hides inner cycle estimates from XLA HLO (compiler_est_us=null), "
                "so paired XLA baselines expose compiler-modeled MXU/HBM efficiency alongside Pallas's "
                "0-byte HBM temporary spill elimination. v6e clock_hz is inferred from published peak rate."
            ),
        },
    }
    if not a.skip_interpret:
        print("=== Running bit-exact interpret=True verification ===", flush=True)
        result["interpret_verification"] = verify_bit_exact()
        print("All interpret=True bit-exact checks PASSED (0 mismatches)!", flush=True)
    print("=== Running real deviceless libtpu compilation ===", flush=True)
    result["compiled"] = compile_suite(a.gens, out)
    out_json = out / "tpu_matrix_fhe_report.json"
    out_json.write_text(json.dumps(result, indent=2, default=str))
    print(f"Wrote {out_json}", flush=True)


if __name__ == "__main__":
    main()
