/-
# `Zk1ComposedSoundness` — Mechanized `BabyBearExt10` Field Irreducibility, Composed Multi-Round RBR
# Escape Decomposition, Dual-Pole `D1b` LogUp Bound, & 24-Layer Qwen3.5 `[CDHZ25]` QROM Certificate

Mechanizes the cryptographic soundness closure (`ZK1`) of `Full24LayerQwen35Receipt`
(`native/qwen35audit/src/{ext10.rs, whir_ext10_24l.rs, full_model_24l_audit.rs, gruen_ext4.rs}`):

1. **`BabyBear` Primality & Genuine Binomial Irreducibility of `X^10 - 11` (`§1`):**
   - Certifies `Nat.Prime 2013265921` (`pBB = 15 * 2^27 + 1`) by Lucas primality at `31`.
   - Proves Serret/Euler non-residue criteria `11^((pBB - 1)/2) = pBB - 1 ≠ 1`,
     `11^((pBB - 1)/5) = 645581151 ≠ 1`, and the exact fifth-root Frobenius table of `ext10.rs`.
   - Constructs `BabyBearExt10 = AdjoinRoot (X^10 - C 11)` over `ZMod pBB` and proves
     **`Irreducible (X^10 - C (11 : ZMod pBB))`** (`ext10Poly_irreducible`), `[BabyBearExt10 : F_p] = 10`,
     `Nat.card BabyBearExt10 = pBB^10 > 2^309`, and the exact `FIELD_MILLIBITS = 309_068` sandwich
     `2^309068 ≤ (pBB^10 - pBB)^1000 ∧ (pBB^10)^1000 < 2^309069`.

2. **Composed Multi-Round RBR Escape Decomposition & Dual-Pole `D1b` LogUp Theorem (`§2`):**
   - Over any finite sample space `Ω` with uniform rational probability `prob`, proves inductive
     multi-round RBR false-acceptance union soundness (`composed_rbr_false_accept_le_sum`):
     if an invalid statement forces `BadState 0`, every round satisfies RBR step soundness outside
     `RoundEscape i`, and terminal verification rejects `BadState (Fin.last R)`, then full verifier
     acceptance occurs with probability at most `∑ i : Fin R, ε i`.
   - Proves product-space quadratic amplification for the upgraded dual-pole `gruen_ext4` LogUp check
     (`dual_pole_logup_prob_le_sq`): two independent non-base pole challenges square the single-pole
     escape bound `(B / |S|)^2`.

3. **Bit-Exact Integer-Millibit Replica of `whir_ext10_24l` & 24-Layer Qwen3.5 Ledger (`§3`):**
   - Replicates `log2Lo`, `log2Hi`, `log2OnePlus`, `sumBits`, `queryBitsWithoutReplacement`,
     `queryBitsMaclaurin`, `johnsonList`, `interpolationMarginO1`, `maskLineBadChallenges`,
     `qromWorkBits`, and `classicalWorkBits` from `native/qwen35audit/src/whir_ext10_24l.rs`.
   - Certifies every `[CWYZ26]` / `[DKT26]` interpolation witness, stage agreement, list bound,
     `D1b` 13-tree LogUp budget (`273_678` mb), 64-job `BlindedEinSum` budget (`296_434` mb),
     `PublicWeight` WHIR cascade (`267_931` mb), `Online` 4-matrix joint WHIR cascade (`270_550` mb),
     composed RBR union (`267_652 ≥ 265_000` mb), `[CDHZ25]` QROM work (`128_825 ≥ 128_000` mb at
     `k = 480 < 512` interactive rounds), and classical work (`198_999 ≥ 190_000` mb).

4. **Falsifier / Refutation Teeth (`§4`):**
   - `tooth_ext4_refutes_128bit_soundness`: `pBB^4 < 2^124 ∧ ¬ (2^128 ≤ pBB^4)`.
   - `tooth_digest256_refutes_128bit_bht_qrom`: 32-byte Merkle digests cap BHT QROM work at
     `81_112 < 128_000` millibits, whereas 50-byte (`Digest400`) digests reach `129_112 > 128_000`.
   - `tooth_ext4_d1b_single_vs_dual_pole_2pow24`: at `m_wit = 24`, single-pole `Ext4` LogUp is
     `< 99` bits (`< 100` bits), whereas upgraded dual-pole `Ext4` LogUp exceeds `194` bits.
   - `tooth_round_overflow_512_rejected`: `qromWorkBits 267652 512 = none`.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Prime

namespace ZkmlResearch.Zk1ComposedSoundness

open Polynomial Module
open scoped BigOperators IntermediateField

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! ## §1. `BabyBear` (`p = 2013265921`) and `BabyBearExt10 = F_p[X]/(X^10 - 11)` -/

/-- `BabyBear` prime `p = 15 * 2^27 + 1 = 2013265921`. -/
def pBB : ℕ := 2013265921

theorem pBB_eq : pBB = 15 * 2 ^ 27 + 1 := by norm_num [pBB]

abbrev FpBB := ZMod pBB

/-- Binary square-and-multiply in `FpBB` (`32` kernel steps under `decide`). -/
def powFuel : ℕ → FpBB → ℕ → FpBB
  | 0, _, _ => 1
  | fuel + 1, a, e =>
    if e = 0 then 1
    else
      let half := powFuel fuel (a * a) (e / 2)
      if e % 2 = 1 then a * half else half

theorem powFuel_eq_pow (fuel : ℕ) :
    ∀ (a : FpBB) (e : ℕ), e < 2 ^ fuel → powFuel fuel a e = a ^ e := by
  induction fuel with
  | zero =>
    intro a e he
    have he0 : e = 0 := by omega
    subst he0; simp [powFuel]
  | succ fuel ih =>
    intro a e he
    rw [pow_succ] at he
    by_cases he0 : e = 0
    · subst he0; simp [powFuel]
    · have hrec := ih (a * a) (e / 2) (by omega)
      have hsq : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by rw [← sq, ← pow_mul]
      by_cases hodd : e % 2 = 1
      · simp only [powFuel, he0, ↓reduceIte, hodd, hrec, hsq, ← pow_succ']; congr 1; omega
      · simp only [powFuel, he0, ↓reduceIte, hodd, hrec, hsq]; congr 1; omega

private theorem prime_dvd_pBB_pred {q : ℕ} (hq : q.Prime) (hdvd : q ∣ pBB - 1) :
    q = 2 ∨ q = 3 ∨ q = 5 := by
  have hfac : pBB - 1 = 2 ^ 27 * (3 * 5) := by norm_num [pBB]
  rw [hfac] at hdvd
  have e : ∀ r : ℕ, r.Prime → q ∣ r → q = r := fun r hr h => (Nat.prime_dvd_prime_iff_eq hq hr).mp h
  rcases hq.dvd_mul.mp hdvd with h | h
  · exact Or.inl (e 2 Nat.prime_two (hq.dvd_of_dvd_pow h))
  rcases hq.dvd_mul.mp h with h | h
  · exact Or.inr <| Or.inl (e 3 (by norm_num) h)
  · exact Or.inr <| Or.inr (e 5 (by norm_num) h)

private theorem lucas_checks_31 :
    powFuel 32 31 (pBB - 1) = 1 ∧
    powFuel 32 31 ((pBB - 1) / 2) ≠ 1 ∧
    powFuel 32 31 ((pBB - 1) / 3) ≠ 1 ∧
    powFuel 32 31 ((pBB - 1) / 5) ≠ 1 := by decide

/-- `pBB = 2013265921` is prime (Lucas certificate at primitive root `31`). -/
theorem pBB_prime : Nat.Prime pBB := by
  have hc := lucas_checks_31
  apply lucas_primality pBB (31 : FpBB)
  · rw [← powFuel_eq_pow 32 31 (pBB - 1) (by norm_num [pBB])]; exact hc.1
  · intro q hq hdvd
    rcases prime_dvd_pBB_pred hq hdvd with rfl | rfl | rfl <;>
      rw [← powFuel_eq_pow 32 31 _ (by norm_num [pBB])]
    exacts [hc.2.1, hc.2.2.1, hc.2.2.2]

instance pBB_fact : Fact (Nat.Prime pBB) := ⟨pBB_prime⟩

/-- Serret quadratic check: `11^((pBB - 1)/2) = pBB - 1 ≠ 1`. -/
theorem eleven_pow_half : (11 : FpBB) ^ ((pBB - 1) / 2) = 2013265920 ∧
    (11 : FpBB) ^ ((pBB - 1) / 2) ≠ 1 := by
  rw [← powFuel_eq_pow 32 11 _ (by norm_num [pBB])]; decide

/-- Serret quintic check (`ZETA5_BB = 645_581_151` in `ext10.rs`): `11^((pBB - 1)/5) = 645581151 ≠ 1`,
and the 5th-root Frobenius table `[1, 645581151, 1956349769, 609564788, 815036133]` sums to `0`. -/
theorem eleven_pow_fifth_and_frob_table :
    (11 : FpBB) ^ ((pBB - 1) / 5) = 645581151 ∧
    (11 : FpBB) ^ ((pBB - 1) / 5) ≠ 1 ∧
    ([1, 645581151, 1956349769, 609564788, 815036133] : List FpBB) =
      (List.range 5).map (fun k => ((645581151 : FpBB) ^ k)) ∧
    ((1 : FpBB) + 645581151 + 1956349769 + 609564788 + 815036133) = 0 := by
  rw [← powFuel_eq_pow 32 11 _ (by norm_num [pBB])]; decide

/-- `11` is not a fifth power in `FpBB`. -/
theorem eleven_not_fifth_power (b : FpBB) : b ^ 5 ≠ 11 := by
  intro h
  have hb : b ≠ 0 := by rintro rfl; exact absurd h (by decide)
  apply eleven_pow_fifth_and_frob_table.2.1
  rw [← h, ← pow_mul, show 5 * ((pBB - 1) / 5) = pBB - 1 by norm_num [pBB]]
  exact ZMod.pow_card_sub_one_eq_one hb

/-- Exponent `(pBB^5 - 1) / 10`: `11^((pBB^5 - 1)/10) ≠ 1` in `FpBB`. -/
private theorem eleven_pow_p5_div10_ne_one : (11 : FpBB) ^ ((pBB ^ 5 - 1) / 10) ≠ 1 := by
  let e := (pBB ^ 5 - 1) / 10
  change (11 : FpBB) ^ e ≠ 1
  have h11 : (11 : FpBB) ≠ 0 := by decide
  have hdiv : e = (pBB - 1) * (e / (pBB - 1)) + e % (pBB - 1) := (Nat.div_add_mod e (pBB - 1)).symm
  have hrem : e % (pBB - 1) = (pBB - 1) / 2 := by decide
  rw [hdiv, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one h11, one_pow, one_mul, hrem]
  exact eleven_pow_half.2

/-- Exponent `(pBB^2 - 1) / 10`: `11^((pBB^2 - 1)/10) ≠ 1` in `FpBB`. -/
private theorem eleven_pow_p2_div10_ne_one : (11 : FpBB) ^ ((pBB ^ 2 - 1) / 10) ≠ 1 := by
  let e := (pBB ^ 2 - 1) / 10
  change (11 : FpBB) ^ e ≠ 1
  have h11 : (11 : FpBB) ≠ 0 := by decide
  have hdiv : e = (pBB - 1) * (e / (pBB - 1)) + e % (pBB - 1) := (Nat.div_add_mod e (pBB - 1)).symm
  have hrem : e % (pBB - 1) = (pBB - 1) / 5 := by decide
  rw [hdiv, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one h11, one_pow, one_mul, hrem]
  exact eleven_pow_fifth_and_frob_table.2.1

noncomputable section Ext10Field

/-- Auxiliary quintic subfield polynomial `V^5 - 11` over `FpBB`. -/
def quinticSubPoly : FpBB[X] := X ^ 5 - C 11

theorem quinticSubPoly_irreducible : Irreducible quinticSubPoly :=
  X_pow_sub_C_irreducible_of_prime (by norm_num) eleven_not_fifth_power

instance quinticSubPoly_fact : Fact (Irreducible quinticSubPoly) := ⟨quinticSubPoly_irreducible⟩

abbrev K5 := AdjoinRoot quinticSubPoly

theorem k5_finrank : finrank FpBB K5 = 5 := by
  change finrank FpBB (FpBB[X] ⧸ Ideal.span {quinticSubPoly}) = 5
  rw [finrank_quotient_span_eq_natDegree]; simp [quinticSubPoly]

instance : Module.Finite FpBB K5 :=
  Module.finite_of_finrank_pos (by rw [k5_finrank]; norm_num)

instance : Finite K5 := Module.finite_of_finite FpBB

theorem k5_natCard : Nat.card K5 = pBB ^ 5 := by
  rw [Module.natCard_eq_pow_finrank (K := FpBB), k5_finrank, Nat.card_zmod]

private theorem root_k5_pow_five :
    (AdjoinRoot.root quinticSubPoly) ^ 5 = algebraMap FpBB K5 11 := by
  have h0 : aeval (AdjoinRoot.root quinticSubPoly) quinticSubPoly = 0 :=
    (AdjoinRoot.aeval_eq quinticSubPoly).trans AdjoinRoot.mk_self
  unfold quinticSubPoly at h0
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0
  exact h0

private theorem root_k5_not_square (y : K5) : y ^ 2 ≠ AdjoinRoot.root quinticSubPoly := by
  intro hy
  let _ : Fintype K5 := Fintype.ofFinite K5
  have hy0 : y ≠ 0 := by
    rintro rfl
    have hv0 : AdjoinRoot.root quinticSubPoly = 0 := by simpa using hy.symm
    have h11 : algebraMap FpBB K5 11 = 0 := by rw [← root_k5_pow_five, hv0, zero_pow (by norm_num)]
    exact absurd ((algebraMap FpBB K5).injective (h11.trans (map_zero _).symm)) (by decide)
  have hcard : Fintype.card K5 = pBB ^ 5 := by rw [← Nat.card_eq_fintype_card, k5_natCard]
  have hfermat : y ^ (pBB ^ 5 - 1) = 1 := by
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one y hy0
  have hexp : pBB ^ 5 - 1 = 2 * (5 * ((pBB ^ 5 - 1) / 10)) := by decide
  rw [hexp, pow_mul, hy, pow_mul, root_k5_pow_five, ← map_pow] at hfermat
  exact eleven_pow_p5_div10_ne_one
    ((algebraMap FpBB K5).injective (hfermat.trans (map_one _).symm))

/-- Quadratic polynomial `X^2 - V` over `K5`. -/
def quadOverK5 : K5[X] := X ^ 2 - C (AdjoinRoot.root quinticSubPoly)

theorem quadOverK5_irreducible : Irreducible quadOverK5 :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two root_k5_not_square

instance quadOverK5_fact : Fact (Irreducible quadOverK5) := ⟨quadOverK5_irreducible⟩

abbrev K10Tower := AdjoinRoot quadOverK5

private theorem k10Tower_finrank_over_k5 : finrank K5 K10Tower = 2 := by
  change finrank K5 (K5[X] ⧸ Ideal.span {quadOverK5}) = 2
  rw [finrank_quotient_span_eq_natDegree]; simp [quadOverK5]

/-- Defining degree-10 binomial `X^10 - 11` of `native/qwen35audit/src/ext10.rs`. -/
def ext10Poly : FpBB[X] := X ^ 10 - C 11

theorem ext10Poly_monic : ext10Poly.Monic := by
  unfold ext10Poly
  exact monic_X_pow_sub_C 11 (by norm_num)

theorem ext10Poly_natDegree : ext10Poly.natDegree = 10 := by
  unfold ext10Poly
  exact natDegree_X_pow_sub_C

/-- **`X^10 - 11` is irreducible over `BabyBear` (`ZMod 2013265921`).** -/
theorem ext10Poly_irreducible : Irreducible ext10Poly := by
  have : Module.Finite K5 K10Tower :=
    Module.finite_of_finrank_pos (by rw [k10Tower_finrank_over_k5]; norm_num)
  have : Module.Finite FpBB K10Tower := Module.Finite.trans K5 K10Tower
  have : Finite K10Tower := Module.finite_of_finite FpBB
  have hfin10 : finrank FpBB K10Tower = 10 := by
    rw [← Module.finrank_mul_finrank FpBB K5 K10Tower, k5_finrank, k10Tower_finrank_over_k5]
  let α : K10Tower := AdjoinRoot.root quadOverK5
  have hα2 : α ^ 2 = algebraMap K5 K10Tower (AdjoinRoot.root quinticSubPoly) := by
    have h0 : aeval α (X ^ 2 - C (AdjoinRoot.root quinticSubPoly)) = aeval α quadOverK5 := rfl
    rw [(AdjoinRoot.aeval_eq quadOverK5).trans AdjoinRoot.mk_self, map_sub, map_pow, aeval_X,
      aeval_C, sub_eq_zero] at h0
    exact h0
  have hα10 : α ^ 10 = algebraMap FpBB K10Tower 11 := by
    calc α ^ 10 = (α ^ 2) ^ 5 := by ring
      _ = (algebraMap K5 K10Tower (AdjoinRoot.root quinticSubPoly)) ^ 5 := by rw [hα2]
      _ = algebraMap K5 K10Tower ((AdjoinRoot.root quinticSubPoly) ^ 5) := (map_pow _ _ 5).symm
      _ = algebraMap K5 K10Tower (algebraMap FpBB K5 11) := by rw [root_k5_pow_five]
      _ = algebraMap FpBB K10Tower 11 := (IsScalarTower.algebraMap_apply FpBB K5 K10Tower 11).symm
  have haeval : aeval α ext10Poly = 0 := by
    unfold ext10Poly
    rw [map_sub, map_pow, aeval_X, aeval_C, hα10, sub_self]
  have hint : IsIntegral FpBB α := .of_finite FpBB α
  have hdvd_poly : minpoly FpBB α ∣ ext10Poly := minpoly.dvd FpBB α haeval
  -- Show `(minpoly FpBB α).natDegree = 10` by ruling out proper divisors `{1, 2, 5}` of `10`:
  let M : IntermediateField FpBB K10Tower := FpBB⟮α⟯
  let d : ℕ := finrank FpBB M
  have hd_eq : d = (minpoly FpBB α).natDegree := IntermediateField.adjoin.finrank hint
  have hd_dvd : d ∣ 10 := ⟨finrank M K10Tower, by
    rw [← hfin10, ← Module.finrank_mul_finrank FpBB M K10Tower]⟩
  have hd_pos : 0 < d := Module.finrank_pos
  let αM : M := ⟨α, IntermediateField.mem_adjoin_simple_self FpBB α⟩
  have hαM_ne : αM ≠ 0 := by
    intro h0
    have hα0 : α = 0 := congrArg Subtype.val h0
    have h11 : algebraMap FpBB K10Tower 11 = 0 := by rw [← hα10, hα0, zero_pow (by norm_num)]
    exact absurd ((algebraMap FpBB K10Tower).injective (h11.trans (map_zero _).symm)) (by decide)
  let _ : Fintype M := Fintype.ofFinite M
  have hM_card : Fintype.card M = pBB ^ d := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := FpBB), Nat.card_zmod]
  have hα_fermat : α ^ (pBB ^ d - 1) = 1 := by
    have hm := FiniteField.pow_card_sub_one_eq_one αM hαM_ne
    rw [hM_card] at hm
    exact congrArg Subtype.val hm
  have hd_not_dvd5 : ¬ (d ∣ 5) := by
    rintro ⟨k, hk⟩
    have hpow_dvd : pBB ^ d - 1 ∣ pBB ^ 5 - 1 := by
      rw [hk, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one (pBB ^ d) k
    rcases hpow_dvd with ⟨c, hc⟩
    have h1 : α ^ (pBB ^ 5 - 1) = 1 := by rw [hc, pow_mul, hα_fermat, one_pow]
    have hexp5 : pBB ^ 5 - 1 = 10 * ((pBB ^ 5 - 1) / 10) := by decide
    rw [hexp5, pow_mul, hα10, ← map_pow] at h1
    exact eleven_pow_p5_div10_ne_one
      ((algebraMap FpBB K10Tower).injective (h1.trans (map_one _).symm))
  have hd_ne2 : d ≠ 2 := by
    intro hd2
    rw [hd2] at hα_fermat
    have hexp2 : pBB ^ 2 - 1 = 10 * ((pBB ^ 2 - 1) / 10) := by decide
    rw [hexp2, pow_mul, hα10, ← map_pow] at hα_fermat
    exact eleven_pow_p2_div10_ne_one
      ((algebraMap FpBB K10Tower).injective (hα_fermat.trans (map_one _).symm))
  have hd10 : d = 10 := by
    have hle10 : d ≤ 10 := Nat.le_of_dvd (by norm_num) hd_dvd
    have hd1 : d ≠ 1 := fun h1 => hd_not_dvd5 ⟨5, by omega⟩
    have hd5 : d ≠ 5 := fun h5 => hd_not_dvd5 ⟨1, by omega⟩
    interval_cases d <;> omega
  have hmin_eq : ext10Poly = minpoly FpBB α :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) ext10Poly_monic hdvd_poly
      (by rw [← hd_eq, hd10, ext10Poly_natDegree])
  rw [hmin_eq]
  exact minpoly.irreducible hint

instance ext10Poly_fact : Fact (Irreducible ext10Poly) := ⟨ext10Poly_irreducible⟩

/-- The extension field `BabyBearExt10 = F_p[X]/(X^10 - 11)` used in `Full24LayerQwen35Receipt`. -/
abbrev BabyBearExt10 := AdjoinRoot ext10Poly

theorem babyBearExt10_finrank : finrank FpBB BabyBearExt10 = 10 := by
  change finrank FpBB (FpBB[X] ⧸ Ideal.span {ext10Poly}) = 10
  rw [finrank_quotient_span_eq_natDegree, ext10Poly_natDegree]

instance : Module.Finite FpBB BabyBearExt10 :=
  Module.finite_of_finrank_pos (by rw [babyBearExt10_finrank]; norm_num)

instance : Finite BabyBearExt10 := Module.finite_of_finite FpBB

theorem babyBearExt10_natCard : Nat.card BabyBearExt10 = pBB ^ 10 := by
  rw [Module.natCard_eq_pow_finrank (K := FpBB), babyBearExt10_finrank, Nat.card_zmod]

set_option exponentiation.threshold 512 in
/-- `|BabyBearExt10| = pBB^10 > 2^309`. -/
theorem babyBearExt10_card_gt_two_pow_309 : 2 ^ 309 < Nat.card BabyBearExt10 := by
  rw [babyBearExt10_natCard]; decide

end Ext10Field

set_option exponentiation.threshold 400000 in
/-- Exact millibit certification of `FIELD_MILLIBITS = 309_068` (`whir_ext10_24l.rs:3519`):
both `|Ext10 \ F_p| = pBB^10 - pBB` and `|Ext10| = pBB^10` lie strictly in `[2^309.068, 2^309.069)`. -/
theorem fieldMillibits_ext10_certified :
    2 ^ 309068 ≤ (pBB ^ 10 - pBB) ^ 1000 ∧ (pBB ^ 10) ^ 1000 < 2 ^ 309069 := by
  constructor <;> decide

/-! ## §2. Composed Multi-Round RBR Escape Decomposition & Dual-Pole `D1b` LogUp Theorem -/

section ProbabilitySpace
open scoped Classical

/-- Uniform rational probability of an event on a finite sample space `Ω`. -/
noncomputable def uniformProb {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℚ :=
  (∑ ω : Ω, if E ω then (1 : ℚ) else 0) / (Fintype.card Ω : ℚ)

theorem uniformProb_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    0 ≤ uniformProb E := by
  unfold uniformProb
  refine div_nonneg (Finset.sum_nonneg fun ω _ => ?_) (Nat.cast_nonneg _)
  split_ifs <;> norm_num

theorem uniformProb_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop}
    (h : ∀ ω, E ω → F ω) :
    uniformProb E ≤ uniformProb F := by
  unfold uniformProb
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · split_ifs <;> norm_num

theorem uniformProb_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    uniformProb (fun ω => E ω ∨ F ω) ≤ uniformProb E + uniformProb F := by
  unfold uniformProb
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]

theorem uniformProb_exists_fin_le {Ω : Type*} [Fintype Ω] {R : ℕ}
    (E : Fin R → Ω → Prop) :
    uniformProb (fun ω => ∃ i : Fin R, E i ω) ≤ ∑ i : Fin R, uniformProb (E i) := by
  induction R with
  | zero =>
    simp [uniformProb]
  | succ m ih =>
    have hsplit : ∀ ω : Ω, (∃ i : Fin (m + 1), E i ω) →
        E 0 ω ∨ ∃ j : Fin m, E j.succ ω := by
      rintro ω ⟨i, hi⟩
      exact Fin.cases (fun h0 => Or.inl h0) (fun j hj => Or.inr ⟨j, hj⟩) i hi
    have ihm := ih (fun j => E j.succ)
    calc uniformProb (fun ω => ∃ i : Fin (m + 1), E i ω)
        ≤ uniformProb (fun ω => E 0 ω ∨ ∃ j : Fin m, E j.succ ω) := uniformProb_mono hsplit
      _ ≤ uniformProb (E 0) + uniformProb (fun ω => ∃ j : Fin m, E j.succ ω) := uniformProb_or_le _ _
      _ ≤ uniformProb (E 0) + ∑ j : Fin m, uniformProb (E j.succ) := by linarith
      _ = ∑ i : Fin (m + 1), uniformProb (E i) :=
          (Fin.sum_univ_succ (fun i => uniformProb (E i))).symm

/-- `R`-round composed interactive protocol execution (`D1b` LogUp + `BlindedEinSum` +
`PublicWeight` WHIR + `Online` 4-matrix WHIR) over joint verifier randomness `Ω`. -/
structure ComposedRbrProtocol (Ω : Type*) (R : ℕ) where
  /-- Round-by-round bad-state predicate (`BadState k ω` means the cheating transcript still
  disagrees with the true 24-layer Qwen3.5 execution after round `k`). -/
  BadState     : Fin (R + 1) → Ω → Prop
  /-- Round-`i` verifier check passes. -/
  RoundAccepts : Fin R → Ω → Prop
  /-- Terminal verifier decision (`FinalCheck` on reduced claims / `final_poly`). -/
  FinalAccepts : Ω → Prop
  /-- Round-`i` RBR soundness escape event (pole collision, Schwartz–Zippel root, OOD/fold/query miss). -/
  RoundEscape  : Fin R → Ω → Prop

/-- Full verifier acceptance across all `R` rounds and terminal checks. -/
def ComposedRbrProtocol.VerifierAccepts {Ω : Type*} {R : ℕ}
    (P : ComposedRbrProtocol Ω R) (ω : Ω) : Prop :=
  (∀ i : Fin R, P.RoundAccepts i ω) ∧ P.FinalAccepts ω

/-- RBR step soundness: a bad state at round `i` that passes `RoundAccepts i` either triggers
`RoundEscape i` or remains bad at round `i + 1`. -/
def ComposedRbrProtocol.StepSound {Ω : Type*} {R : ℕ} (P : ComposedRbrProtocol Ω R) : Prop :=
  ∀ (i : Fin R) (ω : Ω),
    P.BadState i.castSucc ω → P.RoundAccepts i ω →
      P.RoundEscape i ω ∨ P.BadState i.succ ω

/-- Terminal soundness: no bad terminal state passes `FinalAccepts`. -/
def ComposedRbrProtocol.TerminalSound {Ω : Type*} {R : ℕ} (P : ComposedRbrProtocol Ω R) : Prop :=
  ∀ ω : Ω, P.BadState (Fin.last R) ω → ¬ P.FinalAccepts ω

/-- **Inductive Composed RBR Escape Theorem:** every accepted cheating execution must trigger
`RoundEscape i` at some round `i < R`. -/
theorem composed_rbr_accept_implies_escape {Ω : Type*} {R : ℕ}
    (P : ComposedRbrProtocol Ω R) (hstep : P.StepSound) (hterm : P.TerminalSound)
    (ω : Ω) (hbad0 : P.BadState 0 ω) (hacc : P.VerifierAccepts ω) :
    ∃ i : Fin R, P.RoundEscape i ω := by
  have hind : ∀ (k : ℕ) (hk : k ≤ R),
      P.BadState ⟨k, Nat.lt_succ_of_le hk⟩ ω ∨ ∃ i : Fin R, P.RoundEscape i ω := by
    intro k
    induction k with
    | zero => intro _; exact Or.inl hbad0
    | succ n ih =>
      intro hn
      rcases ih (Nat.le_of_succ_le hn) with hbadn | hesc
      · let idx : Fin R := ⟨n, hn⟩
        rcases hstep idx ω hbadn (hacc.1 idx) with hesc_i | hbad_succ
        · exact Or.inr ⟨idx, hesc_i⟩
        · exact Or.inl hbad_succ
      · exact Or.inr hesc
  rcases hind R le_rfl with hbadR | hesc
  · exact False.elim (hterm ω hbadR hacc.2)
  · exact hesc

/-- **Quantitative Composed Multi-Round RBR Soundness Bound (`composed_rbr_false_accept_le_sum`):**
under `StepSound`, `TerminalSound`, and per-round escape bounds `uniformProb (RoundEscape i) ≤ ε i`,
false acceptance on any invalid statement occurs with probability at most `∑ i : Fin R, ε i`. -/
theorem composed_rbr_false_accept_le_sum {Ω : Type*} [Fintype Ω] {R : ℕ}
    (P : ComposedRbrProtocol Ω R)
    (hstep : P.StepSound) (hterm : P.TerminalSound)
    (hbad0 : ∀ ω : Ω, P.BadState 0 ω)
    (ε : Fin R → ℚ) (hε : ∀ i : Fin R, uniformProb (P.RoundEscape i) ≤ ε i) :
    uniformProb P.VerifierAccepts ≤ ∑ i : Fin R, ε i := by
  calc uniformProb P.VerifierAccepts
      ≤ uniformProb (fun ω => ∃ i : Fin R, P.RoundEscape i ω) :=
        uniformProb_mono (fun ω hacc =>
          composed_rbr_accept_implies_escape P hstep hterm ω (hbad0 ω) hacc)
    _ ≤ ∑ i : Fin R, uniformProb (P.RoundEscape i) := uniformProb_exists_fin_le P.RoundEscape
    _ ≤ ∑ i : Fin R, ε i := Finset.sum_le_sum (fun i _ => hε i)

/-- **Dual-Pole `D1b` LogUp Quadratic Soundness Theorem (`gruen_ext4.rs` upgrade):**
if a forged multiset `W ≠ T` induces a non-zero rational discrepancy vanishing on at most `B`
poles in the non-base challenge set `S`, then two independent challenges `(α₀, α₁) ∈ S × S`
simultaneously vanish with probability at most `(B / |S|)^2`. -/
theorem dual_pole_logup_prob_le_sq {S : Type*} [Fintype S] [Nonempty S]
    (BadPole : S → Prop) (B : ℕ)
    (hB : (Finset.univ.filter BadPole).card ≤ B) :
    uniformProb (fun p : S × S => BadPole p.1 ∧ BadPole p.2) ≤
      ((B : ℚ) / (Fintype.card S : ℚ)) ^ 2 := by
  calc uniformProb (fun p : S × S => BadPole p.1 ∧ BadPole p.2)
      = (∑ ω : S × S, if BadPole ω.1 ∧ BadPole ω.2 then (1 : ℚ) else 0) /
          (Fintype.card (S × S) : ℚ) := by
          unfold uniformProb
          congr 1
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : BadPole ω.1 ∧ BadPole ω.2 <;> simp [h]
    _ = (∑ x : S, ∑ y : S, (fun ω : S × S =>
          if BadPole ω.1 ∧ BadPole ω.2 then (1 : ℚ) else 0) (x, y)) /
        (Fintype.card (S × S) : ℚ) := by rw [Fintype.sum_prod_type]
    _ = (∑ a : S, (if BadPole a then (1 : ℚ) else 0) *
          ((Finset.univ.filter BadPole).card : ℚ)) / (Fintype.card (S × S) : ℚ) := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : BadPole a <;> simp [ha, Finset.sum_boole]
    _ = (((Finset.univ.filter BadPole).card : ℚ) / (Fintype.card S : ℚ)) ^ 2 := by
          rw [← Finset.sum_mul, Fintype.card_prod, Nat.cast_mul]
          have hc : (∑ a : S, if BadPole a then (1 : ℚ) else 0) =
              ((Finset.univ.filter BadPole).card : ℚ) := by simp [Finset.sum_boole]
          rw [hc, ← sq, ← sq, ← div_pow]
    _ ≤ ((B : ℚ) / (Fintype.card S : ℚ)) ^ 2 := by
          refine pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ 2
          exact div_le_div_of_nonneg_right (by exact_mod_cast hB) (Nat.cast_nonneg _)

end ProbabilitySpace

/-! ## §3. Bit-Exact Integer-Millibit Replica of `qwen35audit::whir_ext10_24l` & 24L Ledger -/

/-- The 24 squarings of `whir_ext10_24l::log2_lo`. -/
def log2Loop : ℕ → ℕ → ℕ → ℕ
  | 0, _, frac => frac
  | n + 1, y, frac =>
    if 2 ^ 64 ≤ y * y / 2 ^ 63 then log2Loop n (y * y / 2 ^ 63 / 2) (frac + 2 ^ n)
    else log2Loop n (y * y / 2 ^ 63) frac

def normTop (x : ℕ) : ℕ :=
  let e := x.log2
  if 63 ≤ e then x / 2 ^ (e - 63) else x * 2 ^ (63 - e)

/-- `whir_ext10_24l::log2_lo` (lower bound on `1000 * log2 x` for positive `u128` `x`). -/
def log2Lo (x : ℕ) : ℤ :=
  (x.log2 : ℤ) * 1000 + ((log2Loop 24 (normTop x) 0 * 1000 / 2 ^ 24 : ℕ) : ℤ)

/-- `whir_ext10_24l::log2_hi` (upper bound on `1000 * log2 x` for positive `u128` `x`). -/
def log2Hi (x : ℕ) : ℤ := if 2 ^ x.log2 = x then log2Lo x else log2Lo x + 2

def eighths : ℕ → ℕ
  | 0 => 1000 | 1 => 918 | 2 => 841 | 3 => 772 | 4 => 708 | 5 => 649 | 6 => 595 | _ => 546

/-- `whir_ext10_24l::log2_one_plus`. -/
def log2OnePlus (d : ℕ) : ℤ :=
  if 40 ≤ d / 125 / 8 then 1
  else ((min ((1443 * eighths (d / 125 % 8) + 999) / 1000 / 2 ^ (d / 125 / 8)) 999 : ℕ) : ℤ) + 1

/-- `whir_ext10_24l::sum_bits`: lower bound on `-1000 * log2(2^(-a/1000) + 2^(-b/1000))`. -/
def sumBits (a b : ℤ) : ℤ := min a b - log2OnePlus (a - b).natAbs

def foldSumBits : List ℤ → ℤ
  | [] => 0
  | x :: xs => xs.foldl sumBits x

/-- Soundness constants of `whir_ext10_24l.rs` (`§6`). -/
def fieldMillibits : ℤ := 309068
def digestMillibits : ℤ := 400000
def qromRbrConst : ℤ := 8322
def qromMerkleConst : ℤ := 12640
def qromSlack : ℤ := 23
def stageListCap : ℕ := 16384

def qromSumBits (rbr logT : ℤ) : ℤ :=
  sumBits (rbr - qromRbrConst - qromSlack - 2 * logT)
    (digestMillibits - qromMerkleConst - qromSlack - 3 * logT)

def classicalSumBits (rbr logT : ℤ) : ℤ :=
  sumBits (rbr - logT) (digestMillibits - 2000 - 2 * logT)

def scanWork (f : ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, w => w
  | n + 1, w => if 0 ≤ f w then w else scanWork f n (w - 1)

def qromWorkTerms (rbr : ℤ) : ℤ × ℤ :=
  ((rbr - qromRbrConst - qromSlack).tdiv 2, (digestMillibits - qromMerkleConst - qromSlack) / 3)

def qromWorkBits (rbr : ℤ) (rounds : ℕ) : Option ℤ :=
  let hi := min (qromWorkTerms rbr).1 (qromWorkTerms rbr).2
  if rounds < 512 ∧ 24000 ≤ hi ∧ 0 ≤ qromSumBits rbr 24000 then
    some (scanWork (qromSumBits rbr) (hi - 24000).toNat hi)
  else none

def classicalWorkBits (rbr : ℤ) : Option ℤ :=
  let hi := min rbr ((digestMillibits - 2000) / 2)
  if 0 ≤ classicalSumBits rbr 0 then some (scanWork (classicalSumBits rbr) hi.toNat hi) else none

/-- Directed hypergeometric query bound `whir_ext10_24l::query_bits_without_replacement`. -/
def queryBitsWithoutReplacement (n a q : ℕ) : ℤ :=
  let (mant, exp) := (List.range q).foldl (fun (st : ℕ × ℕ) i =>
    let m := (st.1 * (a - i) + (n - i - 1)) / (n - i)
    let shift := 63 - m.log2
    (m * 2 ^ shift, st.2 + shift)) (2 ^ 64, 0)
  (exp : ℤ) * 1000 + 64000 - log2Hi mant

/-- Maclaurin / i.i.d. query bound `whir_ext10_24l::query_bits_maclaurin`. -/
def queryBitsMaclaurin (n a q : ℕ) : ℤ :=
  let (mant, exp) := (List.range q).foldl (fun (st : ℕ × ℕ) _ =>
    let m := (st.1 * a + (n - 1)) / n
    let shift := 63 - m.log2
    (m * 2 ^ shift, st.2 + shift)) (2 ^ 64, 0)
  (exp : ℤ) * 1000 + 64000 - log2Hi mant

/-- Johnson list bound `whir_ext10_24l::johnson_list`. -/
def johnsonList (n agree d : ℕ) : Option ℕ :=
  if d ≤ agree ∧ n * d < agree * agree then
    some (n * (agree - d) / (agree * agree - n * d))
  else none

/-- Closed-form `O(1)` `[CWYZ26]` interpolation margin `whir_ext10_24l::interpolation_margin_o1`. -/
def interpolationMarginO1 (n d a m bigD : ℕ) : Option (ℕ × ℤ) :=
  if bigD + 1 ≤ m * a then
    let bigM := min bigD ((m * a - (bigD + 1)) / d)
    if bigM = 0 then none
    else
      let capA : ℤ := (m * a - bigD : ℕ)
      let capB : ℤ := (bigD + 1 : ℕ)
      let mm : ℤ := bigM
      let dd : ℤ := d
      let sum1 : ℤ := mm * (mm + 1) / 2
      let sum2 : ℤ := mm * (mm + 1) * (2 * mm + 1) / 6
      let lhs : ℤ := capA * capB * (mm + 1) - (capA + dd * capB) * sum1 + dd * sum2
      let ss : ℤ := min bigM (m - 1)
      let mI : ℤ := m
      let sSum1 : ℤ := ss * (ss + 1) / 2
      let sSum2 : ℤ := ss * (ss + 1) * (2 * ss + 1) / 6
      let rhs : ℤ := (n : ℤ) * (mI * capB * (ss + 1) - (mI + capB) * sSum1 + sSum2)
      some (bigM, lhs - rhs)
  else none

/-- Certifies `[CWYZ26]` affine fold list numerator `list + 2 * list0 + 1` at witness `(m, bigD)`. -/
def affineFoldNumeratorCert (n d a m bigD : ℕ) : Option ℕ :=
  if a < 1 then none
  else
    match johnsonList n (a - 1) (d + 1), johnsonList n (a - 1) d, interpolationMarginO1 n d a m bigD with
    | some lst, some lst0, some (bigM, margin) =>
      let nonpers := max (2 * log2Hi bigD)
        (2000 + 2 * log2Hi d + 2 * log2Hi bigM + 3 * log2Hi bigD) + 1000 + 2 * log2Hi n
      if 0 < margin ∧ nonpers < fieldMillibits then some (lst + 2 * lst0 + 1) else none
    | _, _, _ => none

/-- `mask_line_bad_challenges`: `(lineCovers, b_cf)` for `[DKT26]` Theorem 5.12 (`d = 1`). -/
def maskLineBadChallenges (blowup rem m : ℕ) : ℕ :=
  ((2 * m + 1) ^ 3 * (blowup * 2 ^ rem) ^ 2 + 3 * (2 ^ rem + 1) - 1) / (3 * (2 ^ rem + 1))

def lineCovers (blowup rem m a : ℕ) : Bool :=
  (2 * m + 1) ^ 2 * (blowup * 2 ^ rem) * (2 ^ rem + 2) ≤ (2 * m * a) ^ 2

structure StageWitness where
  blowup : ℕ
  stepVars : ℕ
  queries : ℕ
  remAfter : ℕ
  agreement : ℕ
  wordList : ℕ
  list : ℕ
  queryBits : ℤ
  foldBits : ℤ
  /-- Per-fold-level `(m, bigD)` `[CWYZ26]` interpolation witnesses (`length = stepVars`). -/
  foldWitnesses : List (ℕ × ℕ)

/-- Certifies a WHIR stage (`compute_whir_stage_bound`) from its explicit `[CWYZ26]` witnesses. -/
def stageCertified (s : StageWitness) : Bool :=
  let fibers := s.blowup * 2 ^ s.remAfter
  let points := fibers * 2 ^ s.stepVars
  let foldNums : List (Option ℕ) := s.foldWitnesses.zipIdx.map fun ((m, bigD), lv) =>
    let sc := 2 ^ lv
    let n := fibers * sc
    affineFoldNumeratorCert n (n / s.blowup + 2) (s.agreement * sc) m bigD
  decide (s.foldWitnesses.length = s.stepVars) &&
    decide (s.agreement + s.stepVars ≤ fibers) &&
    decide (foldNums.all Option.isSome) &&
    decide (foldNums.foldl (fun acc o => max acc (o.getD 0)) 0 = s.list) &&
    decide (s.stepVars * s.list + 1 < stageListCap) &&
    johnsonList points (s.agreement * 2 ^ s.stepVars) (points / s.blowup + 2) == some s.wordList &&
    decide (min (queryBitsWithoutReplacement fibers (s.agreement + s.stepVars) s.queries)
      (queryBitsMaclaurin points ((s.agreement + s.stepVars) * 2 ^ s.stepVars) s.queries) = s.queryBits) &&
    decide (fieldMillibits - log2Hi s.list = s.foldBits)

/-- Recomputes `(unionBits, worstRoundBits, maskBits)` of a certified WHIR cascade. -/
def cascadeLedger (logCells numClaims frontScRounds maskM : ℕ) (stages : List StageWitness) :
    Option (ℤ × ℤ × ℤ) :=
  if ¬ stages.all stageCertified then none
  else
    match stages with
    | [] => none
    | st0 :: _ =>
      let rem0 := logCells - st0.stepVars
      if ¬ lineCovers st0.blowup rem0 maskM st0.agreement then none
      else
        match johnsonList (st0.blowup * 2 ^ rem0) st0.agreement (2 ^ rem0 + 1) with
        | none => none
        | some pairs =>
          let bCf := maskLineBadChallenges st0.blowup rem0 maskM
          let maskBits := fieldMillibits - log2Hi (max (bCf + pairs) 1)
          let initEvs : List ℤ :=
            [maskBits, fieldMillibits - log2Hi (max numClaims 1 * st0.wordList)] ++
            List.replicate frontScRounds (fieldMillibits - log2Hi (2 * st0.wordList))
          let (_, stageEvs) := stages.zipIdx.foldl (fun (acc : ℕ × List ℤ) (st, i) =>
            let rCur := acc.1
            let deg := 2 ^ rCur + 2
            let ood := min (2 * (fieldMillibits - log2Hi deg) + 1000 - 2 * log2Hi st.wordList)
              (fieldMillibits - log2Hi (2 * st.wordList))
            let qbBase := st.queryBits - 1000
            let qb := match stages[i + 1]? with
              | some nxt => min qbBase
                  (fieldMillibits - log2Hi ((st.queries + 2) * nxt.wordList) - 1000)
              | none => qbBase
            (rCur - st.stepVars, acc.2 ++ [ood] ++ List.replicate st.stepVars st.foldBits ++ [qb])
          ) (logCells, [])
          let allEvs := initEvs ++ stageEvs
          let worst := allEvs.foldl min maskBits
          some (foldSumBits allEvs, worst, maskBits)

/-- Canonical `PublicWeight` (`mc = 22, mr = 9`) 4-stage progressive WHIR witnesses. -/
def pubWeightStages : List StageWitness :=
  [ { blowup := 4, stepVars := 3, queries := 276, remAfter := 19,
      agreement := 1063558, wordList := 35, list := 106, queryBits := 270348, foldBits := 302339,
      foldWitnesses := [(32, 869), (32, 867), (32, 866)] },
    { blowup := 64, stepVars := 4, queries := 94, remAfter := 15,
      agreement := 263374, wordList := 748, list := 2263, queryBits := 281362, foldBits := 297922,
      foldWitnesses := [(1024, 566448), (512, 195058), (256, 119241), (256, 108788)] },
    { blowup := 256, stepVars := 4, queries := 70, remAfter := 11,
      agreement := 33379, wordList := 407, list := 1258, queryBits := 278121, foldBits := 298770,
      foldWitnesses := [(1024, 288100), (128, 29629), (64, 18427), (64, 16173)] },
    { blowup := 256, stepVars := 4, queries := 70, remAfter := 7,
      agreement := 2215, wordList := 96, list := 325, queryBits := 271900, foldBits := 300722,
      foldWitnesses := [(1024, 77495), (32, 1931), (16, 1121), (16, 1001)] } ]

/-- Canonical `Online` (`mc = 19, w0 = 2^20`) 4-stage progressive WHIR witnesses. -/
def onlineWhirStages : List StageWitness :=
  [ { blowup := 8, stepVars := 4, queries := 190, remAfter := 16,
      agreement := 191546, wordList := 28, list := 85, queryBits := 276000, foldBits := 302657,
      foldWitnesses := [(16, 405), (16, 403), (16, 402), (16, 401)] },
    { blowup := 64, stepVars := 3, queries := 94, remAfter := 13,
      agreement := 66129, wordList := 389, list := 1186, queryBits := 280771, foldBits := 298855,
      foldWitnesses := [(1024, 277760), (256, 53654), (128, 32983)] },
    { blowup := 256, stepVars := 3, queries := 70, remAfter := 10,
      agreement := 16820, wordList := 287, list := 898, queryBits := 277328, foldBits := 299256,
      foldWitnesses := [(1024, 202138), (64, 13610), (64, 10206)] },
    { blowup := 256, stepVars := 3, queries := 70, remAfter := 7,
      agreement := 2215, wordList := 97, list := 325, queryBits := 271945, foldBits := 300722,
      foldWitnesses := [(1024, 77495), (32, 1931), (16, 1121)] } ]

/-- Canonical 8 `D1b` virtual range-bucket `(m_wit, m_tab)` plans + 5 public-LUT `(m_wit, m_tab, cols)` plans. -/
def canonicalRangeDims24L : List (ℕ × ℕ) :=
  [(24, 9), (24, 9), (24, 13), (24, 13), (24, 16), (24, 16), (24, 16), (23, 16)]

def canonicalLutDims24L : List (ℕ × ℕ × ℕ) :=
  [(23, 15, 2), (19, 15, 2), (15, 15, 2), (15, 15, 2), (17, 17, 5)]

private def d1bTreeEventsWith (cubicBits : ℤ) (mWit mTab : ℕ) : List ℤ :=
  [fieldMillibits - log2Hi (2 ^ mWit + 2 ^ mTab)] ++
  ((List.range (mWit + 1)).flatMap fun step =>
    [fieldMillibits] ++ List.replicate step cubicBits ++ [fieldMillibits])

def d1bTreeEvents (mWit mTab : ℕ) : List ℤ :=
  d1bTreeEventsWith (fieldMillibits - log2Hi 3) mWit mTab

private def d1bUnionBitsWith (cubicBits : ℤ) : ℤ :=
  let rEvs := canonicalRangeDims24L.flatMap fun (mw, mt) => d1bTreeEventsWith cubicBits mw mt
  let lEvs := canonicalLutDims24L.flatMap fun (mw, mt, cols) =>
    let degC := max (cols - 1) 1
    let badBeta := degC * 2 ^ mt + degC * 2 ^ (2 * mt - 1)
    [fieldMillibits - log2Hi badBeta] ++ d1bTreeEventsWith cubicBits mw mt
  foldSumBits (rEvs ++ lEvs)

def d1bUnionBits24L : ℤ := d1bUnionBitsWith (fieldMillibits - log2Hi 3)

/-- Canonical 64 `BlindedEinSumExt10` sumcheck round counts of `all_gmask_specs_24l()`. -/
def canonicalEinSumRounds24L : List ℕ :=
  [15, 15, 15, 15, 16, 20, 9, 13, 13, 13, 13, 14, 15, 15, 17, 10,
   20, 21, 19, 17, 17, 17, 18, 18, 16, 16, 14, 14, 14, 14, 14, 14,
   10, 14, 11, 17, 16, 17, 17, 16, 17, 20, 13, 13, 20, 18, 14, 14,
   14, 10, 18, 21, 20, 10, 10, 20, 21, 14, 14, 21, 19, 11, 11, 19]

private def einsumUnionBitsWith (cubicBits sz28Bits sz22Bits : ℤ) : ℤ :=
  let evs := (canonicalEinSumRounds24L.flatMap fun m =>
      [sz28Bits, fieldMillibits] ++ List.replicate m cubicBits) ++
    List.replicate 18 sz22Bits
  foldSumBits evs

def einsumUnionBits24L : ℤ :=
  einsumUnionBitsWith (fieldMillibits - log2Hi 3) (fieldMillibits - log2Hi 28) (fieldMillibits - log2Hi 22)

private theorem d1bUnionBits24L_eq : d1bUnionBits24L = 273678 := by
  have hc3 : fieldMillibits - log2Hi 3 = 307482 := by decide
  unfold d1bUnionBits24L
  rw [hc3]
  decide

private theorem einsumUnionBits24L_eq : einsumUnionBits24L = 296434 := by
  have hc3 : fieldMillibits - log2Hi 3 = 307482 := by decide
  have hc28 : fieldMillibits - log2Hi 28 = 304259 := by decide
  have hc22 : fieldMillibits - log2Hi 22 = 304607 := by decide
  unfold einsumUnionBits24L
  rw [hc3, hc28, hc22]
  decide

private theorem pubWeightWhir_eq :
    cascadeLedger 22 21 31 35 pubWeightStages = some (267931, 269202, 269202) := by decide

private theorem onlineWhir_eq :
    cascadeLedger 20 336 124 15 onlineWhirStages = some (270550, 270945, 273789) := by decide

/-- **Bit-Exact 24-Layer Qwen3.5 `ZK1` Composed Soundness Certificate (`qwen35_full24l_zk1_certified`):**
recomputes every subprotocol union and `[CDHZ25]` QROM / classical work level, matching
`Full24LSoundnessSummary` (`whir_ext10_24l.rs`) to the single millibit:
- `d1bUnionBits24L = 273_678`, `einsumUnionBits24L = 296_434`,
- `PublicWeight` WHIR (`mc = 22`): `union = 267_931`, `worst = 269_202`, `mask_m = 35`, `mask = 269_202`,
- `Online` 4-matrix WHIR (`mc = 19`): `union = 270_550`, `worst = 270_945`, `mask_m = 15`, `mask = 273_789`,
- `composedUnionRbr = 267_652 ≥ 265_000` (`267.652` bits RBR),
- `qromWorkBits 267_652 480 = some 128_825` (`128.825 ≥ 128.0` bits `[CDHZ25]` QROM, `480 < 512` rounds),
- `classicalWorkBits 267_652 = some 198_999` (`198.999 ≥ 190.0` bits classical). -/
theorem qwen35_full24l_zk1_certified :
    d1bUnionBits24L = 273678 ∧
    einsumUnionBits24L = 296434 ∧
    canonicalEinSumRounds24L.length = 64 ∧
    cascadeLedger 22 21 31 35 pubWeightStages = some (267931, 269202, 269202) ∧
    cascadeLedger 20 336 124 15 onlineWhirStages = some (270550, 270945, 273789) ∧
    sumBits (sumBits 273678 296434) (sumBits 267931 270550) = 267652 ∧
    265000 ≤ (267652 : ℤ) ∧
    qromWorkBits 267652 480 = some 128825 ∧
    0 ≤ qromSumBits 267652 128825 ∧
    qromSumBits 267652 128826 < 0 ∧
    128000 ≤ (128825 : ℤ) ∧
    qromWorkBits 269202 480 = some 129027 ∧
    classicalWorkBits 267652 = some 198999 ∧
    190000 ≤ (198999 : ℤ) := by
  refine ⟨d1bUnionBits24L_eq, einsumUnionBits24L_eq, ?_, pubWeightWhir_eq, onlineWhir_eq, ?_⟩ <;> decide

/-! ## §4. Falsifier & Architectural Necessity Teeth -/

/-- **Tooth 1 (`BabyBear Ext4` ceiling):** `|Ext4| = pBB^4 < 2^124`, refuting `128`-bit soundness
for even a single degree-1 sumcheck or folding challenge over `Ext4`. -/
theorem tooth_ext4_refutes_128bit_soundness :
    pBB ^ 4 < 2 ^ 124 ∧ ¬ (2 ^ 128 ≤ pBB ^ 4) := by decide

/-- **Tooth 2 (`256`-bit vs `400`-bit Merkle BHT QROM ceiling):** a 32-byte (`256_000`-millibit)
Merkle digest caps the `[CDHZ25]` BHT term at `81_112 < 128_000` millibits regardless of field size,
whereas 50-byte (`Digest400`, `400_000`-millibit) digests reach `129_112 > 128_000` millibits. -/
theorem tooth_digest256_refutes_128bit_bht_qrom :
    ((256000 - qromMerkleConst - qromSlack) / 3 : ℤ) = 81112 ∧
    ((256000 - qromMerkleConst - qromSlack) / 3 : ℤ) < 128000 ∧
    (qromWorkTerms 0).2 = 129112 ∧
    128000 < (qromWorkTerms 0).2 := by decide

set_option exponentiation.threshold 512 in
/-- **Tooth 3 (Single-pole vs upgraded dual-pole `Ext4` `D1b` LogUp at `m_wit = 24`):**
at `2 * 2^24` poles, a single non-base `Ext4` challenge gives `< 99` bits (`pBB^4 - pBB < 2^99 * (2 * 2^24)`),
whereas two independent non-base `Ext4` challenges (`gruen_ext4.rs` upgrade) exceed `194` bits! -/
theorem tooth_ext4_d1b_single_vs_dual_pole_2pow24 :
    pBB ^ 4 - pBB < 2 ^ 99 * (2 * 2 ^ 24) ∧
    2 ^ 194 * (2 * 2 ^ 24) ^ 2 < (pBB ^ 4 - pBB) ^ 2 := by
  constructor <;> decide

/-- **Tooth 4 (Fiat–Shamir `k < 512` round cap):** without lockstep `D1b` + lockstep `BlindedEinSum`
batching (`k = 480 < 512`), reaching `512` interactive rounds is fail-closed rejected (`none`). -/
theorem tooth_round_overflow_512_rejected :
    qromWorkBits 267652 512 = none ∧ qromWorkBits 267652 4000 = none := by decide

/-! ## §5. Pinned Kernel Axiom Footprint (`0` custom axioms, `0` `sorry`) -/

/-- info: 'ZkmlResearch.Zk1ComposedSoundness.pBB_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pBB_prime
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.eleven_pow_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eleven_pow_half
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.eleven_pow_fifth_and_frob_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eleven_pow_fifth_and_frob_table
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.ext10Poly_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ext10Poly_irreducible
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.babyBearExt10_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms babyBearExt10_finrank
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.babyBearExt10_natCard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms babyBearExt10_natCard
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.babyBearExt10_card_gt_two_pow_309' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms babyBearExt10_card_gt_two_pow_309
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.fieldMillibits_ext10_certified' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms fieldMillibits_ext10_certified
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.composed_rbr_accept_implies_escape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms composed_rbr_accept_implies_escape
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.composed_rbr_false_accept_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms composed_rbr_false_accept_le_sum
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.dual_pole_logup_prob_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dual_pole_logup_prob_le_sq
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.qwen35_full24l_zk1_certified' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms qwen35_full24l_zk1_certified
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.tooth_ext4_refutes_128bit_soundness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms tooth_ext4_refutes_128bit_soundness
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.tooth_digest256_refutes_128bit_bht_qrom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms tooth_digest256_refutes_128bit_bht_qrom
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.tooth_ext4_d1b_single_vs_dual_pole_2pow24' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms tooth_ext4_d1b_single_vs_dual_pole_2pow24
/-- info: 'ZkmlResearch.Zk1ComposedSoundness.tooth_round_overflow_512_rejected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms tooth_round_overflow_512_rejected

end ZkmlResearch.Zk1ComposedSoundness
