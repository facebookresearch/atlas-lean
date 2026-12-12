/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.Proportionality
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Finite probability tests for log-amount proportionality -/

open MeasureTheory ProbabilityTheory

namespace ProportionalityTest

noncomputable section

private def law : Measure (Fin 4) := Measure.uniformOfFinset Finset.univ

private instance : IsProbabilityMeasure law where
  measure_univ := by
    simp only [law, Measure.uniformOfFinset_apply, Set.mem_univ,
      Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (by norm_num) (by norm_num)

-- The four equally weighted points realize all sign pairs once.
private def a : Fin 4 → ℝ := ![-1, -1, 1, 1]
private def b : Fin 4 → ℝ := ![-1, 1, -1, 1]

private theorem mean (f : Fin 4 → ℝ) :
    ∫ i, f i ∂law = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
  norm_num [law, measureReal_def, Measure.uniformOfFinset_apply_singleton]
  ring

private theorem score (f g : Fin 4 → ℝ) : proportionality law f g =
    2 * (law[f * g] - law[f] * law[g]) /
      ((law[f ^ 2] - law[f] ^ 2) + (law[g ^ 2] - law[g] ^ 2)) := by
  rw [proportionality_covariance_formula MemLp.of_discrete MemLp.of_discrete,
    covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, variance_eq_sub MemLp.of_discrete,
    variance_eq_sub MemLp.of_discrete]

private theorem raw_score : proportionality law a b = 0 := by
  rw [score]
  norm_num [mean, Pi.pow_apply, Pi.mul_apply, a, b, Matrix.cons_val]

private theorem divided_score :
    proportionality law (fun i ↦ Real.log (Real.exp (a i) / Real.exp (2 * a i)))
      (fun i ↦ Real.log (Real.exp (b i) / Real.exp (2 * a i))) = 2 / 3 := by
  simp only [Real.log_div (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp]
  rw [score]
  norm_num [mean, Pi.pow_apply, Pi.mul_apply, a, b, Matrix.cons_val]

-- A common positive random divisor leaves the log differences unchanged, but not the score.
private theorem sharedRandomDivisor : let X := fun i ↦ Real.exp (a i)
    let Y := fun i ↦ Real.exp (b i)
    let Z := fun i ↦ Real.exp (2 * a i)
    (∀ i, 0 < X i ∧ 0 < Y i ∧ 0 < Z i) ∧
      (∀ᵐ i ∂law, Real.log (X i / Z i) - Real.log (Y i / Z i) = Real.log (X i / Y i)) ∧
      proportionality law (Real.log ∘ X) (Real.log ∘ Y) = 0 ∧
      proportionality law (fun i ↦ Real.log (X i / Z i))
        (fun i ↦ Real.log (Y i / Z i)) = 2 / 3 := by
  dsimp only
  refine ⟨fun _ ↦ ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩,
    log_sub_log_div_common (.of_forall fun _ ↦ Real.exp_pos _) (.of_forall fun _ ↦ Real.exp_pos _)
      (.of_forall fun _ ↦ Real.exp_pos _), ?_, divided_score⟩
  simpa only [Function.comp_def, Real.log_exp] using raw_score

-- The other direction of random rescaling: multiply by exp(a), rather than divide by it.
private theorem sharedRandomMultiplier :
    proportionality law (fun i ↦ Real.log (Real.exp (a i) * Real.exp (a i)))
    (fun i ↦ Real.log (Real.exp (b i) * Real.exp (a i))) = 2 / 3 := by
  simp only [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp]
  rw [score]
  norm_num [mean, Pi.pow_apply, Pi.mul_apply, a, b, Matrix.cons_val]

-- If both logs are constant, the denominator is zero, not evidence of proportionality.
private theorem bothConstant :
    Var[fun _ : Fin 4 ↦ (1 : ℝ); law] + Var[fun _ : Fin 4 ↦ (2 : ℝ); law] = 0 ∧
    proportionality law (fun _ ↦ 1) (fun _ ↦ 2) = 0 := by
  rw [score]
  norm_num [variance_eq_sub MemLp.of_discrete, mean, Pi.pow_apply, Pi.mul_apply]

-- A single constant leaves a positive denominator; a negatively correlated pair can be interior.
private theorem oneConstantAndNegative : proportionality law (fun _ ↦ 1) b = 0 ∧
    proportionality law a (fun i ↦ -2 * a i) = -(4 / 5) := by
  rw [score, score]
  norm_num [mean, Pi.pow_apply, Pi.mul_apply, a, b, Matrix.cons_val]

-- At T = 0 the ordinary variance-ratio formula gives +1, the unguarded reciprocal gives −1.
private theorem zeroRatio :
    Var[a - a; law] = 0 ∧ 0 < Var[a + a; law] ∧ proportionality law a a = 1 ∧
    proportionality law a a ≠ 1 - 2 / (1 + 1 / (Var[a - a; law] / Var[a + a; law])) := by
  rw [score]
  norm_num [score, variance_eq_sub MemLp.of_discrete, mean, Pi.pow_apply, Pi.add_apply,
    Pi.mul_apply, a, Matrix.cons_val]

-- A reciprocal pair has zero sum variance but its original coefficient is defined.
private theorem reciprocalPair : Var[a + (-a); law] = 0 ∧ proportionality law a (-a) = -1 := by
  rw [score]
  norm_num [variance_eq_sub MemLp.of_discrete, mean, Pi.pow_apply, Pi.neg_apply, Pi.mul_apply,
    a, Matrix.cons_val]

-- Perfect Pearson correlation with unequal scales is not the positive proportionality endpoint.
private theorem unequalScales : pearsonRatio law a (fun i ↦ 2 * a i) = 1 ∧
    proportionality law a (fun i ↦ 2 * a i) = 4 / 5 := by
  rw [score, pearsonRatio, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  norm_num [populationSD, variance_eq_sub MemLp.of_discrete, mean, Pi.pow_apply, Pi.mul_apply,
    a, Matrix.cons_val]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

-- An atom of mass zero can violate the pointwise version of a perfect log relationship.
private def supported : Measure (Fin 3) := Measure.uniformOfFinset {0, 1}

private instance : IsProbabilityMeasure supported where
  measure_univ := by
    norm_num [supported, Measure.uniformOfFinset_apply]
    exact ENNReal.div_self (by norm_num) (by norm_num)

private theorem mean_supported (f : Fin 3 → ℝ) : ∫ i, f i ∂supported = (f 0 + f 1) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  norm_num [supported, measureReal_def, Measure.uniformOfFinset_apply_singleton]
  ring

private theorem off_support :
    let f : Fin 3 → ℝ := ![0, 1, 0]
    let g : Fin 3 → ℝ := ![0, 1, 3]
    proportionality supported f g = 1 ∧ ¬ ∃ c : ℝ, ∀ i, f i - g i = c := by
  dsimp only
  constructor
  · rw [proportionality_covariance_formula MemLp.of_discrete MemLp.of_discrete,
      covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    norm_num [variance_eq_sub MemLp.of_discrete, mean_supported, Pi.pow_apply, Pi.mul_apply,
      Matrix.cons_val]
  · rintro ⟨c, h⟩
    have h0 := h 0
    have h2 := h 2
    norm_num [Matrix.cons_val] at h0 h2
    linarith

-- In the appendix the unsquared transformed slope would predict 1/2 instead of 4/5.
private theorem unsquared_slope_fails :
    let g := fun i ↦ 2 * a i
    let T := Var[a - g; law] / Var[a + g; law]
    T = 1 / 9 ∧ proportionality law a g ≠ (1 - √T) / (1 + √T) := by
  dsimp only
  rw [score]
  norm_num [variance_eq_sub MemLp.of_discrete, mean, Pi.pow_apply, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, a, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail, Real.sqrt_div]
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

-- Reversing the difference reverses the sign in Proposition 1(iv).
private theorem oriented_diagonals :
    let g := fun i ↦ 2 * a i
    proportionality law (a + g) (a - g) = -(3 / 5) ∧
      proportionality law (a + g) (g - a) = 3 / 5 := by
  dsimp only
  rw [score, score]
  norm_num [mean, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, a, Matrix.cons_val,
    Matrix.vecHead, Matrix.vecTail]

private theorem probabilities (s : Set (Fin 4)) : law.real s =
    (s.indicator 1 0 + s.indicator 1 1 + s.indicator 1 2 + s.indicator 1 3) / 4 := by
  rw [← integral_indicator_one s.toFinite.measurableSet, mean]

-- Every pair of signs has probability one quarter, so the coordinates are independent fair signs.
private theorem independentSigns : a ⟂ᵢ[law] b := by
  classical
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t _ _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  change law.real _ = law.real _ * law.real _
  simp only [probabilities, Set.indicator_apply, Pi.one_apply, Set.mem_preimage,
    Set.mem_inter_iff, a, b, Matrix.cons_val]
  by_cases hs : (-1 : ℝ) ∈ s <;> by_cases hs' : (1 : ℝ) ∈ s <;>
    by_cases ht : (-1 : ℝ) ∈ t <;> by_cases ht' : (1 : ℝ) ∈ t <;>
      norm_num [hs, hs', ht, ht']

end

end ProportionalityTest
