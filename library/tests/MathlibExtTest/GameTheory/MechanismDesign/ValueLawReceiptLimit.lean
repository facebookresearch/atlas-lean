/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ValueLawReceiptLimit
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tests for expected receipts under limits of revenue curves

One buyer with the value law of `r = min (2q) (1 - q)` (monopoly price `2`, peak `2/3` at `1/3`).
Its expected receipt is `p/(p + 1)` on `(0, 2]` and `0` above `2`.
* Upper semicontinuity along the prices `2 + 1/(n+1) → 2`: the receipts are `0`, below `2/3 + ε`.
* Control: the receipt jumps up at the limit (`0` along the sequence, `2/3` at `2`), so there is
  no lower semicontinuity.
* Monotonicity in the curves at the price `2`, against `s = min (2q) ((3/2)(1 - q)) ≥ r`.
* Tail and small-raise feasibility for the constant family `R_Δ = r` (`r(0) = 0 < 1`, receipt
  below `1` at every price `≥ 2`, at most `1` on `(1, 2]`).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.ValueLawReceiptLimit

private lemma concave_affine (s u : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + u * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring)⟩

/-- The curve `min (2q) (1 - q)`. -/
private noncomputable def r (q : ℝ) : ℝ := min (2 * q) (1 - q)

private lemma r_concave : ConcaveOn ℝ (Icc 0 1) r := by
  refine ((concave_affine 0 2).inf (concave_affine 1 (-1))).congr fun q _ => ?_
  change min (0 + 2 * q) (1 + -1 * q) = min (2 * q) (1 - q)
  congr 1 <;> ring

private lemma r_cont : ContinuousOn r (Icc 0 1) := by unfold r; fun_prop
private lemma r0 : 0 ≤ r 0 := by norm_num [r]

private lemma sq_le {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) : sellQuantile r p = 1 / (p + 1) := by
  rw [sellQuantile_of_linearTail (a := 1 / 3) r_cont r0 (by norm_num) (by norm_num)
    (fun q hq => by simp only [r]; rw [min_eq_right (by linarith [hq.1]),
      min_eq_right (by norm_num)]; field_simp) (by norm_num [r]) hp (by norm_num [r]; linarith)]
  norm_num [r]
  field_simp

private lemma sq_gt {p : ℝ} (hp : 2 < p) : sellQuantile r p = 0 := by
  have : sellSet r p = {0} := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hq, h⟩
      by_contra hne
      have hq0 : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
      have := h.trans (min_le_left _ _)
      nlinarith
    · rintro rfl; exact ⟨⟨le_rfl, zero_le_one⟩, by norm_num [r]⟩
  rw [sellQuantile, this, csSup_singleton]

private lemma receipt (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) =
      p * sellQuantile r p := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, valueLaw_real_Iio r_concave r_cont r0]
  ring

private lemma receipt_le {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) = p / (p + 1) := by
  rw [receipt, sq_le hp hp2]; field_simp

private lemma receipt_gt {p : ℝ} (hp : 2 < p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) = 0 := by
  rw [receipt, sq_gt hp, mul_zero]

private lemma tendsto_P : Tendsto (fun n : ℕ => 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
  have h2 := (tendsto_const_nhds (x := (2 : ℝ)) (f := atTop)).add
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h2

/-- Upper semicontinuity along `2 + 1/(n+1) → 2` for the constant family. -/
example : ∀ᶠ n : ℕ in atTop,
    ∫ v, anonymousReceipt (2 + 1 / ((n : ℝ) + 1)) v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) <
      ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) + 1 / 10 :=
  eventually_integral_anonymousReceipt_lt_add (R := fun _ _ => r) (rr := fun _ => r)
    (fun _ => r_concave) (fun _ => r_cont) (fun _ => r0)
    (fun _ ε hε => Eventually.of_forall fun _ q _ => by simpa using hε) (fun _ _ => r_concave)
    (fun _ _ => r0) (fun _ _ => r_cont) two_pos tendsto_P (by norm_num)

/-- Control: the receipt jumps up at the limit, `0` along the sequence and `2/3` at `2`. -/
example : (∀ n : ℕ, ∫ v, anonymousReceipt (2 + 1 / ((n : ℝ) + 1)) v
      ∂Measure.pi (fun _ : Fin 1 => valueLaw r) = 0) ∧
    ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) = 2 / 3 :=
  ⟨fun n => receipt_gt (lt_add_of_pos_right 2 (by positivity)), by
    rw [receipt_le two_pos le_rfl]; norm_num⟩

/-- High prices earn less than `1` for the constant family. -/
example : ∃ M > 0, ∀ᶠ _Δ in 𝓝[>] (0 : ℝ), ∀ p ≥ M,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) < 1 :=
  exists_eventually_integral_anonymousReceipt_lt_one (R := fun _ _ => r) (rr := fun _ => r)
    (fun _ => r_cont) (by simp [r]) (fun _ ε hε => Eventually.of_forall fun _ q _ => by
      simpa using hε) (fun _ _ => r_concave) (fun _ _ => r0) (fun _ _ => r_cont)

/-- Small raises stay feasible, for the constant family with `v₀ = 2`. -/
example : ∀ᶠ _Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p →
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) ≤ 1 := by
  have hle : ∀ p, 1 < p → p ≤ 2 →
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) ≤ 1 := by
    intro p hp hp2
    rw [receipt_le (by linarith) hp2, div_le_one (by linarith)]
    linarith
  exact eventually_integral_anonymousReceipt_le_one (R := fun _ _ => r) (rr := fun _ => r)
    (fun _ => r_concave) (fun _ => r_cont) (fun _ => r0) (by simp [r]) two_pos
    (fun p hp => by
      rcases eq_or_lt_of_le hp with h | h
      · rw [← h, receipt_le two_pos le_rfl]; norm_num
      · rw [receipt_gt h]; norm_num)
    (fun _ ε hε => Eventually.of_forall fun _ q _ => by simpa using hε) (fun _ _ => r_concave)
    (fun _ _ => r0) (fun _ _ => r_cont) (Eventually.of_forall fun _ => hle)

/-- `s = min (2q) ((3/2)(1 - q)) ≥ r` on `[0, 1]`. -/
private noncomputable def s (q : ℝ) : ℝ := min (2 * q) (3 / 2 * (1 - q))

private lemma s_concave : ConcaveOn ℝ (Icc 0 1) s := by
  refine ((concave_affine 0 2).inf (concave_affine (3 / 2) (-(3 / 2)))).congr fun q _ => ?_
  change min (0 + 2 * q) (3 / 2 + -(3 / 2) * q) = min (2 * q) (3 / 2 * (1 - q))
  congr 1 <;> ring

private lemma s_cont : ContinuousOn s (Icc 0 1) := by unfold s; fun_prop

/-- Monotonicity in the curves: the receipt of `2` for the law of `r` is at most that for `s`. -/
example : ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) ≤
    ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => valueLaw s) :=
  integral_anonymousReceipt_mono (rr := fun _ => r) (ss := fun _ => s) (fun _ => r_concave)
    (fun _ => r_cont) (fun _ => r0) (fun _ => s_concave) (fun _ => s_cont)
    (fun _ q hq => by simp only [r, s]; exact min_le_min le_rfl (by nlinarith [hq.2]))
    zero_le_two

#print axioms eventually_integral_anonymousReceipt_lt_add
#print axioms exists_eventually_integral_anonymousReceipt_lt_one
#print axioms eventually_integral_anonymousReceipt_le_one
#print axioms integral_anonymousReceipt_mono

end MathlibExtTest.GameTheory.MechanismDesign.ValueLawReceiptLimit
