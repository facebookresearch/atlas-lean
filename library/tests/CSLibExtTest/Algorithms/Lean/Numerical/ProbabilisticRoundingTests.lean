/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.ProbabilisticRounding

/-!
# Tests for the probabilistic rounding error model

At precision one, `4/5` and `4/3` both round to `1`, with relative errors `1/4` and `-1/4`.
A fair coin gives them mean zero. We check the rounding and probabilities independently before
using the model API, including for a constant error paired with the coin and for a repeated coin.
-/

namespace Cslib.Algorithms.Lean.FloatingPoint

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

-- Certify the two hand-computed roundings using the public significand bounds.
private theorem fl_one_of_nearest {x : ℝ} (hx : 0 < x) (e m : ℤ)
    (hlo : (2 : ℝ) ^ e ≤ x) (hhi : x < (2 : ℝ) ^ (e + 1))
    (hm : (m : ℝ) * 2 ^ e = 1) (hdist : |x / (2 : ℝ) ^ e - m| < 1 / 2) : fl 1 x = 1 := by
  have hepos : (0 : ℝ) < 2 ^ ulpExp 1 x := two_zpow_pos _
  have hs := scaled_bounds (p := 1) (by omega) hx.ne'
  rw [abs_of_pos (div_pos hx hepos), le_div_iff₀ hepos, div_lt_iff₀ hepos] at hs
  norm_num at hs
  have hs' : x < (2 : ℝ) ^ (ulpExp 1 x + 1) := by
    rw [zpow_add_one₀ two_ne_zero, mul_comm]
    exact hs.2
  have hmono {a b : ℤ} : (2 : ℝ) ^ a < 2 ^ b ↔ a < b := zpow_lt_zpow_iff_right₀ (by norm_num)
  have hl := hmono.mp (hlo.trans_lt hs')
  have hu := hmono.mp (hs.1.trans_lt hhi)
  have he : ulpExp 1 x = e := by omega
  have hnear := abs_rne_sub_le_half (x / (2 : ℝ) ^ e)
  have hlt : |(rne (x / (2 : ℝ) ^ e) : ℝ) - m| < 1 :=
    (abs_sub_le _ (x / (2 : ℝ) ^ e) _).trans_lt (by linarith)
  have hInt : |rne (x / (2 : ℝ) ^ e) - m| < 1 := by exact_mod_cast hlt
  have hr : rne (x / (2 : ℝ) ^ e) = m := by
    rw [abs_lt] at hInt
    omega
  have h := fl_sub_eq (p := 1) x
  rw [he, hr, sub_mul, div_mul_cancel₀ _ (two_zpow_pos e).ne', hm] at h
  linarith

private noncomputable def input (b : Bool) : ℝ := if b then 4 / 5 else 4 / 3

private noncomputable def signedError (b : Bool) : ℝ := if b then 1 / 4 else -(1 / 4)

private theorem fl_input (b : Bool) : fl 1 (input b) = 1 := by
  cases b
  · exact fl_one_of_nearest (by norm_num [input]) 0 1 (by norm_num [input])
      (by norm_num [input]) (by norm_num) (by norm_num [input, abs_of_nonneg])
  · exact fl_one_of_nearest (by norm_num [input]) (-1) 2 (by norm_num [input])
      (by norm_num [input]) (by norm_num) (by norm_num [input, abs_of_nonpos])

private theorem signedError_spec (b : Bool) :
    fl 1 (input b) = input b * (1 + signedError b) ∧
      |signedError b| ≤ 2 ^ (- (1 : ℤ)) ∧ (input b = 0 → signedError b = 0) := by
  rw [fl_input]
  cases b <;> norm_num [input, signedError, abs_of_nonneg, abs_of_nonpos]

private noncomputable def fairCoin : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure fairCoin where
  measure_univ := by
    simp only [fairCoin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.coe_add]
    norm_cast
    norm_num

private theorem integral_signedError : (∫ b, signedError b ∂fairCoin) = 0 := by
  have hint (b : Bool) : Integrable signedError (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (a := b) (by simp)).smul_measure (by simp)
  rw [fairCoin, integral_add_measure (hint false) (hint true)]
  norm_num [integral_smul_measure, integral_dirac, signedError]

private theorem fairCoin_true : fairCoin {true} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  simp [fairCoin, smul_eq_mul]

private theorem signedError_event : signedError ⁻¹' ({1 / 4} : Set ℝ) = {true} := by
  ext b
  cases b <;> norm_num [signedError]

-- The same fair sign used twice gives a joint probability 1/2, not 1/4.
private theorem not_independent_repeated : ¬ iIndepFun (fun _ : Bool ↦ signedError) fairCoin := by
  intro h
  have hpair := h.indepFun (i := false) (j := true) (by decide)
  have hs : MeasurableSet ({1 / 4} : Set ℝ) := measurableSet_singleton _
  have hmul := hpair.measure_inter_preimage_eq_mul _ _ hs hs
  simp only [signedError_event, Set.inter_self, fairCoin_true, ← ENNReal.coe_mul] at hmul
  norm_cast at hmul
  norm_num at hmul

private noncomputable def exactResult (i : Bool) : Bool → ℝ := if i then input else fun _ ↦ 0

private noncomputable def error (i : Bool) : Bool → ℝ := if i then signedError else fun _ ↦ 0

-- One constant and one fair sign are independent even though their laws differ.
private theorem independent_with_zero : iIndepFun error fairCoin := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s sets hs
  have hcases : ∀ s : Finset Bool, s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = {false, true} := by
    decide
  rcases hcases s with rfl | rfl | rfl | rfl
  · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty,
      measure_univ]
  · simp
  · simp
  · have hp := indepFun_const_left (μ := fairCoin) (mβ := inferInstance) (mβ' := inferInstance)
      (0 : ℝ) signedError
    rw [Finset.set_biInter_insert]
    simpa [error] using hp.measure_inter_preimage_eq_mul
      (sets false) (sets true) (hs false (by simp)) (hs true (by simp))

-- One-outcome and empty-index boundary cases, including the formal precision-zero extension.
example : IsIndependentRoundingModel (Measure.dirac true) 0
    (fun (_ : Unit) (_ : Bool) ↦ 0) (fun _ _ ↦ 0) := by
  apply isIndependentRoundingModel_iff.mpr
  refine ⟨fun _ ↦ measurable_const, iIndepFun.of_subsingleton, fun _ ↦ by simp, fun _ _ ↦ ?_⟩
  norm_num [fl_zero]

example (x δ : Empty → Bool → ℝ) : IsIndependentRoundingModel fairCoin 1 x δ :=
  isIndependentRoundingModel_iff.mpr
    ⟨(fun i ↦ i.elim), iIndepFun.of_subsingleton, (fun i ↦ i.elim), fun i ↦ i.elim⟩

example : IsIndependentRoundingModel fairCoin 1 exactResult error := by
  apply isIndependentRoundingModel_iff.mpr
  refine ⟨fun i ↦ measurable_of_countable (error i), independent_with_zero, ?_, ?_⟩
  · intro i
    cases i <;> simp [error, integral_signedError]
  · intro i b
    cases i
    · norm_num [exactResult, error, fl_zero]
    · exact signedError_spec b

-- Under the biased law the genuine rounding error at `4/3` has mean `-1/4`.
example : ¬ IsIndependentRoundingModel (Measure.dirac false) 1
    (fun _ : Unit ↦ input) (fun _ ↦ signedError) := by
  intro h
  have hmean := (isIndependentRoundingModel_iff.mp h).2.2.1 ()
  norm_num [integral_dirac, signedError] at hmean

example : ¬ IsIndependentRoundingModel fairCoin 1
    (fun _ : Bool ↦ input) (fun _ ↦ signedError) :=
  fun h ↦ not_independent_repeated (isIndependentRoundingModel_iff.mp h).2.1

-- Setting a genuine nonzero error to zero would be centered, but it breaks the rounding equation.
example : ¬ IsIndependentRoundingModel fairCoin 1
    (fun _ : Unit ↦ input) (fun _ _ ↦ 0) := by
  intro h
  have heq : fl 1 (input true) = input true * (1 + 0) :=
    ((isIndependentRoundingModel_iff.mp h).2.2.2 () true).1
  rw [fl_input] at heq
  norm_num [input] at heq

-- A nonzero error at an exact zero is ruled out even though the multiplicative equation alone
-- does not constrain it. The fair sign is still bounded, centered and independent on one index.
example : ¬ IsIndependentRoundingModel fairCoin 1
    (fun (_ : Unit) (_ : Bool) ↦ 0) (fun _ ↦ signedError) := by
  intro h
  have hzero := ((isIndependentRoundingModel_iff.mp h).2.2.2 () true).2.2 rfl
  norm_num [signedError] at hzero

-- Client: read the pointwise unit-roundoff bound and the expectation from the public API.
example (h : IsIndependentRoundingModel fairCoin 1 exactResult error) (b : Bool) :
    |error true b| ≤ 1 / 2 ∧ (∫ ω, error true ω ∂fairCoin) = 0 := by
  obtain ⟨_, _, hmean, hround⟩ := isIndependentRoundingModel_iff.mp h
  exact ⟨by simpa using (hround true b).2.1, hmean true⟩

end Cslib.Algorithms.Lean.FloatingPoint
