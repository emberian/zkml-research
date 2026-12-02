# All-24-Layer `Qwen3.5-0.8B-Base` Batched `Ext10` + `Digest400` Johnson-WHIR Weld (`ZK1` Soundness Closure)

- **Scope & Status:** `[EXECUTED]` full 24-layer end-to-end cryptographic receipt (`Full24LayerQwen35Receipt`, Rust `--release`, `#![deny(warnings)]` + `-D warnings`) over local pretrained `Qwen/Qwen3.5-0.8B-Base` (`18` Gated-DeltaNet `[0,1,2, 4,5,6, 8,9,10, 12,13,14, 16,17,18, 20,21,22]` + `6` Full-Attention GQA `[3, 7, 11, 15, 19, 23]` + `24` SwiGLU MLPs + `48` layer RMSNorms + `embed_tokens` + `final_norm` + `248,320`-vocab tied `lm_head` greedy argmax) on a `16`-token real BPE prompt, upgraded to **`BabyBear Ext10` (`>= 265`-bit composed RBR) + 50-byte `Digest400` (`>= 128`-bit `[CDHZ25]` QROM) + progressive shift-batched Johnson-radius WHIR**, with Lean 4.35.0 mechanization (`0 sorry`, `0` custom `axiom`).
- **Artifacts:** [`ext10.rs`](../native/qwen35audit/src/ext10.rs), [`whir_ext10_24l.rs`](../native/qwen35audit/src/whir_ext10_24l.rs), [`full_model_24l_audit.rs`](../native/qwen35audit/src/full_model_24l_audit.rs), [`gruen_ext4.rs`](../native/qwen35audit/src/gruen_ext4.rs), [`full_24l_qwen35_turn.rs`](../native/qwen35audit/tests/full_24l_qwen35_turn.rs), [`Zk1ComposedSoundness.lean`](../research/zk1_composed_rbr_qrom_2026_12_01/Zk1ComposedSoundness.lean), [`verify_lean.sh`](../research/zk1_composed_rbr_qrom_2026_12_01/verify_lean.sh).

## 1. Refutation of Prior `Ext4` / `Digest256` / Single-Layer Caveats & `ZK1` Architecture
- `[REFUTED: single-layer Layer-8 WHIR audit]` Earlier `PayableComputeReceipt` ([`unified_turn_weld.rs`](../native/qwen35audit/src/unified_turn_weld.rs)) and `StreamingGdnCarryReceipt` ([`streaming_gdn_carry.rs`](../native/qwen35audit/src/streaming_gdn_carry.rs)) executed all 24 layers in host Rust but proved only 1 GDN layer (`Layer 8`) in WHIR, leaving Layers `0..7` and `9..23` unproved against a dishonest provider.
- `[REFUTED: prior Ext4 / 256-bit digest 24-layer ceiling]` The initial 24-layer `Ext4` receipt (`3,867,720 B`, `134.00 ms` verify) was capped at `~97.2` bits classical (`< 49` bits QROM) because `|Ext4| = P^4 ≈ 2^{123.63} < 2^{128}`, single-pole `D1b` LogUp over `2^{24}` entries had collision bound `~2^{-97.2}`, 32-byte Merkle digests capped `[CDHZ25]` BHT QROM security at `(256 - 12.663)/3 = 81.11 bits < 128 bits`, and unique-decoding WHIR (`mc <= 15`) inflated Stage-0 column openings to `3.87 MB`.
- `[DERIVED]` **Degree-10 Extension `Ext10 = F_P[X]/(X^{10} - 11)` & Nonced `Digest400` Commitments ([`ext10.rs`](../native/qwen35audit/src/ext10.rs)):**
  - Over `P = 2,013,265,921 = 15 * 2^{27} + 1`, `11^{(P-1)/2} = P - 1 != 1` and `11^{(P-1)/5} = 645,581,151 != 1`, so `X^{10} - 11` is irreducible (`|Ext10| = P^{10} ≈ 2^{309.069}`, `FIELD_MILLIBITS = 309,068`).
  - Quadratic-over-quintic (`K_5[X]/(X^2 - V)`, `V = X^2`) Karatsuba multiplication uses `75` integer products + `10` constant-reciprocal `u64` reductions (`reduce_u128_bb`, `0` software `u128` divisions); Frobenius Itoh–Tsujii tower inversion uses `1` basefield `binv`.
  - Merkle trees use 50-byte (`400`-bit) `cSHAKE256` digests (`Digest400`, BHT QROM ceiling `(400,000 - 12,640 - 23)/3 = 129,112` millibits `> 128` bits), 32-byte (`256`-bit) per-tree nonces, 32-byte Stage-0 online column salts, and a 512-bit-state `Ext10Transcript` tracking exact interactive Fiat–Shamir rounds (`k = 480 < 512`) and verifier oracle calls (`q_V + k <= 32,768`).
- `[DERIVED]` **Dual-Pole Legacy `Ext4` `D1b` Upgrade ([`gruen_ext4.rs`](../native/qwen35audit/src/gruen_ext4.rs)):** Legacy `Ext4` `D1bRangeExt4Proof` (`prove_d1b_range_ext4`, `verify_d1b_range_ext4`, `prove_d1b_public_table_ext4`, `verify_d1b_public_table_ext4`) now squeezes two independent non-base `Ext4 \ F_P` poles `(alpha_0, alpha_1)` reduced in a single shared GKR tree walk (`root_p0 == 0` and `root_p1 == 0` at one `z_leaf`), tightening the `m_wit = 24` LogUp bound from `< 99` bits to `> 194` bits while keeping all existing `Ext4` callers compatible.
- `[DERIVED]` **Cached Public Checkpoint Commitment (`WeightModelRoot24L`, `mc = 22, mr = 9, usable_rows = 271, blow_0 = 4`):** Packs all `320` `model.language_model.*` tensors of `Qwen/Qwen3.5-0.8B-Base` quantized at `S_W = 512` (`i16`, checked finite in `[-32767, 32767]`) into `20` prefix-aligned subtables (`w0 = 2^{22}, n0 = 2^{24}`), binding `weight_whir_root` (`Digest400`), `safetensors_param_root` (`Digest400`), `bpe_rom_root` (`Digest400`), and wrap-freedom L1 guards (`max_row_l1 = 41,087 <= 44,000`, `max_conv_l1 = 1,305 <= 8,192`, `max_gain_abs = 3,232 <= 8,192`, `max_gdn_qk_gain = 91 <= 128`, `max_scalar_abs = 5,419 <= 8,192`). Opened via progressive shift-batched Johnson-radius WHIR `[(4, 3, 276), (64, 4, 94), (256, 4, 70), (256, 4, 70)]` with uniform linear `d = 1` proximity weights (`[DKT26]` Theorem 5.12).
- `[DERIVED]` **Four Layer-Batched Online ZK Super-Matrices (`mc = 19, w0 = 2^{20}, blow_0 = 8, n0 = 2^{23}`) Sharing ONE Joint Stage-0 Salted `Digest400` Merkle Tree:**
  - `M0` (`40` subtables, `rd = 128`): all `18` GDN layers (`QKV`, causal `conv1d`, `SiLU`, `B/A` gates, `Softplus`, `ExpNeg`, `GAMMA` decay recurrence, `DKK`, `BG`, `L_WY`, `DQK`, `A_WY`, `V_BETA`, triangular `U_WY` solve, `Y_WY` readout, gated `out_proj`).
  - `M1` (`31` subtables, `rd = 16`): all `6` GQA layers (`Q/Gate/K/V`, exact `Q10` `RoPE` on rotary dims `0..64` + identity tail `64..256`, causal `Q K^T`, `M_MAX`/`SEL_MAX`, `ExpNeg` row sum `Z_SM` + `Z_SM_M1` endpoint `[1, 65536]`, `P_SM @ V_PROJ`, sigmoid gate, `O_proj`).
  - `M2` (`38` subtables, `rd = 64`): 24-layer `M2_H_CARRY` / `M2_H_IN` / `M2_H_MID`, 24-layer SwiGLU MLP (`gate_proj`, `up_proj`, `SiLU`, `down_proj`), `248,320`-vocab tied `lm_head` `LOGITS` + `DIFF_ARGMAX`, `5` public-LUT `D1b` multiplicities (`SiLU`, `Sigmoid`, `Softplus`, `ExpNeg`, 5-tuple `Rsqrt`), `10` `GMaskExt10` basefield limbs (`64` sumcheck masks, `4,096` coeffs/limb), and `8` virtual `D1b` range-bucket multiplicity tables (`m_tab in {9, 13, 16}`).
  - `M3` (`72` subtables, `rd = 64`): all `49` `1024`-dim `RMSNorm`s (`Norm1024`), `54` `128`-dim GDN norms (`NormGdn128`), and `60` `256`-dim GQA Q/K norms (`NormGqa256`).
  - Opened jointly via 4-matrix lockstep `row_sc` (`26` rounds) + shared `col_sc` (`20` rounds) + progressive shift-batched Johnson-radius WHIR `[(8, 4, 190), (64, 3, 94), (256, 3, 70), (256, 3, 70)]`, while all `13` `D1b` trees (`327` lockstep rounds) and all `64` `BlindedEinSumExt10` checks (`23` lockstep rounds) run in lockstep so total Fiat–Shamir rounds equal **`k = 480 < 512`**.
- `[DERIVED]` **Zero-Gap Cross-Layer Weld & BabyBear (`P = 2,013,265,921`) Wrap-Freedom:** Every integer equation's LHS-vs-RHS magnitude is `< P/2 = 1,006,632,960` against arbitrary range-valid adversarial witnesses (`<= 983.36M < P/2` on matmuls, `<= 570.42M < P/2` on `RMSNorm`, `<= 964.61M < P/2` on GDN WY, `<= 978.95M < P/2` on GQA `P @ V`), and tied `WST_EMBED` proves least-index greedy argmax `LOGITS[v*] - LOGITS[v] - [v < v*] == DIFF_ARGMAX[v] >= 0` across all `248,320` tokens.

## 2. `[EXECUTED]` Release Benchmarks, Composed Millibit Soundness Ledger, & 10 Adversarial Falsifiers
Command:
```bash
CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_TARGET_DIR="$HOME/dev/zkml-research/native/target" RUSTFLAGS="-D warnings" \
  cargo test --manifest-path "$HOME/dev/zkml-research/native/Cargo.toml" --release -p qwen35audit --test full_24l_qwen35_turn -- --nocapture
```
- `[EXECUTED]` **Prompt (`16` real BPE tokens):** `"The largest planet in our solar system is Jupiter, and the capital of France is"` -> `[760, 7526, 11247, 303, 1004, 12570, 1785, 369, 48017, 11, 321, 279, 6511, 314, 9338, 369]`.
- `[EXECUTED]` **Exact Top-1 Parity:** 24-layer `f32` reference `top1 = 11751 (" Paris", logit = 20.3712)` [`3,484.84 ms`] == proved 24-layer integer receipt `top1 = 11751 (" Paris", scaled_logit = 15.6914)`.
- `[EXECUTED]` **Timings & Canonical Wire Size:**
  - `WeightModelRoot24L` precomputation (`320` tensors, `Digest400`, `mc = 22, mr = 9, blow_0 = 4`): `21,628.80 ms` (cached across turns).
  - `24`-layer online prove (`64` lockstep `GMaskExt10` sumchecks + `13` lockstep `D1b` trees + `2` progressive Johnson-WHIR cascades): `212,464.95 ms`.
  - Standalone `verify_full_24l_qwen35_receipt` (including inline `compute_full_24l_composed_soundness` enforcement): **`38.10 ms`** (`3.9x` below the `< 150.0 ms` target and `3.5x` faster than the prior `134.00 ms` `Ext4` verifier via `SparseGMaskLimbs`, `reduce_u128_bb`, and parallel `MerkleMultiProof50` / LUT evaluation).
  - Canonical wire receipt size: **`2,491,203 B` (`2,432.82 KiB`)** — **`35.59%` smaller** (`-1,376,517 B`) than the prior `3,867,720 B` `Ext4` receipt while raising QROM security from `< 49` bits to **`128.825` bits**!
- `[EXECUTED]` **Inline-Verified Integer-Millibit Soundness Ledger (`Full24LSoundnessSummary`):**

| Component / Metric | Millibits (`mb`) | Bits | Threshold / Constraint |
| :--- | ---: | ---: | :--- |
| Extension field `\|Ext10 \ F_P\|` (`FIELD_MILLIBITS`) | `309,068` | `309.068` | `X^{10} - 11` irreducible over `F_P` |
| Nonced `cSHAKE256` Merkle digest (`DIGEST_MILLIBITS`) | `400,000` | `400.000` | BHT ceiling `129,112 mb > 128,000 mb` |
| Interactive Fiat–Shamir rounds `k` | `480` rounds | — | `k < 512`, `q_V + k <= 32,768` |
| `13`-tree lockstep `D1b` LogUp-GKR union | `273,678` | `273.678` | `8` range (`m_wit <= 24`) + `5` tuple LUTs |
| `64`-job lockstep `BlindedEinSumExt10` + linear welds union | `296,434` | `296.434` | `64` cubic sumchecks + `18` degree-`<=22` welds |
| `PublicWeight` progressive Johnson-WHIR union (`mc = 22`) | `267,931` | `267.931` | `mask_m = 35`, `mask_bits = 269,202` |
| `Online` 4-matrix progressive Johnson-WHIR union (`mc = 19`) | `270,550` | `270.550` | `mask_m = 15`, `mask_bits = 273,789` |
| **Worst single-round RBR soundness** | **`269,202`** | **`269.202`** | `>= 265,000 mb` (`129.027`b QROM) |
| **Full composed additive union RBR soundness** | **`267,652`** | **`267.652`** | **`>= 265,000 mb` (`+2.652` bits margin)** |
| **`[CDHZ25]` compiled QROM security (`qrom_work_bits`)** | **`128,825`** | **`128.825`** | **`>= 128,000 mb` (`+0.825` bits margin)** |
| **Compiled classical security (`classical_work_bits`)** | **`198,999`** | **`198.999`** | **`>= 190,000 mb` (`+8.999` bits margin)** |

- `[EXECUTED]` **All `10/10` Freshly Re-Committed Layer-Tamper Falsifiers (+ 2 Canonical Wire/Limb Malleability Checks) Deterministically Rejected at Exact Target Boundaries:**
  1. `EmbedTokensHIn0` (`+1` in `h_in[0]`): `PublicWeight row sumcheck round 0 failed`.
  2. `Layer0GdnWyUwy` (`+1` in L0 `U_wy`): `BlindedEinSumExt10Proof round 0 failed`.
  3. `Layer3GqaQkRopeSoftmax` (`+1` in L3 RoPE `qh_r`): `BlindedEinSumExt10Proof round 0 failed`.
  4. `Layer11GqaOProj` (`+1` in L11 `O_proj`): `BlindedEinSumExt10Proof round 0 failed`.
  5. `Layer14SwiGluSiluDownProj` (forged `mlp_out != swiglu · W_down[14]` with locally valid `RMSNorm`/`SiLU`/`WY`): `BlindedEinSumExt10Proof round 0 failed`.
  6. `Layer14SwiGluMul` (`+1` in L14 `sw` product): `BlindedEinSumExt10Proof round 0 failed`.
  7. `Layer14SwiGluSiluLut` (`+1` in L14 `SiLU` output `gs` with consistent downstream `sw`, `down_proj`, and Layers `15..23`): `D1b tuple terminal layer check failed`.
  8. `CrossLayerSpliceL7ToL8` (`h_out[7] != h_in[8]` with valid prefix & suffix): `WHIR matrix 2 row sumcheck round 0 failed`.
  9. `Layer22RmsNormScale` (`+1` in L22 `rho`): `BlindedEinSumExt10Proof round 0 failed`.
  10. `FinalLmHeadArgmaxToken` (forged argmax token ID): `lm_head greedy argmax dominance equation failed`.
  - Malleated non-zero `final_lockstep_sc` and non-canonical `Ext10` limb (`>= P`): rejected by `validate_receipt_canonical_invariants` and byte-exact `from_bytes` round-trip check.

## 3. `[EXECUTED]` Lean 4.35.0 Composed RBR & `[CDHZ25]` QROM Mechanization & Explicit Non-Claims
Command: `bash research/zk1_composed_rbr_qrom_2026_12_01/verify_lean.sh` (`exit 0`, `881` lines, `16` `#guard_msgs` `#print axioms` pins, `0 sorry`, `0` custom `axiom`, `0 native_decide`, `-DwarningAsError=true`; temporary `.olean` directory cleaned on exit).
- `[EXECUTED]` **Mechanized Theorem Inventory ([`Zk1ComposedSoundness.lean`](../research/zk1_composed_rbr_qrom_2026_12_01/Zk1ComposedSoundness.lean)):**
  - `pBB_prime`, `eleven_pow_half`, `eleven_pow_fifth_and_frob_table`, `ext10Poly_irreducible`, `babyBearExt10_finrank`, `babyBearExt10_natCard`, `babyBearExt10_card_gt_two_pow_309`, `fieldMillibits_ext10_certified`: genuine polynomial irreducibility of `X^{10} - 11` over `ZMod 2013265921`, `[BabyBearExt10 : F_P] = 10`, `|BabyBearExt10| = P^{10} > 2^{309}`, and exact millibit sandwich `2^{309068} <= (P^{10} - P)^{1000} < (P^{10})^{1000} < 2^{309069}`.
  - `composed_rbr_accept_implies_escape`, `composed_rbr_false_accept_le_sum`, `dual_pole_logup_prob_le_sq`: inductive multi-round RBR escape decomposition & additive union bound over finite probability spaces, plus quadratic soundness `(B / |S|)^2` of the upgraded dual-pole `D1b` LogUp protocol.
  - `qwen35_full24l_zk1_certified`: bit-for-bit kernel certification of every `[CWYZ26]` / `[DKT26]` interpolation margin, stage list bound, `D1b` union (`273,678`), `BlindedEinSum` union (`296,434`), `PublicWeight` WHIR union (`267,931`), `Online` WHIR union (`270,550`), composed RBR union (`267,652 >= 265,000`), `[CDHZ25]` QROM work (`128,825 >= 128,000` at `k = 480 < 512`), and classical work (`198,999 >= 190,000`).
  - Refutation teeth: `tooth_ext4_refutes_128bit_soundness` (`P^4 < 2^{124}`), `tooth_digest256_refutes_128bit_bht_qrom` (`81,112 < 128,000` vs `129,112 > 128,000`), `tooth_ext4_d1b_single_vs_dual_pole_2pow24` (`< 99` bits single-pole vs `> 194` bits dual-pole), and `tooth_round_overflow_512_rejected` (`qromWorkBits 267652 512 = none`).
- `[OPEN]` **Explicit Non-Claims:** (1) `WeightModelRoot24L` binds `safetensors_param_root` and `weight_whir_root` via deterministic offline checkpoint setup rather than an in-circuit BF16-to-`i16` quantization proof. (2) While committed witness tables and sumchecks are masked (`GMaskExt10`, Stage-0 column salts, `[DKT26]` mask-line proximity), `linear_point_evals` and `D1b` leaf evaluations are disclosed in the receipt, so full receipt-wide HVZK simulation over those auxiliary point evaluations is not claimed.

*Metered queries — Scry: 0 · Kagi: 0 · eprint.iacr.org downloads: 0.*
