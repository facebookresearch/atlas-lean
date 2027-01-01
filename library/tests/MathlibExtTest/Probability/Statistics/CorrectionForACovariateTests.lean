/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.CorrectionForACovariate

/-!
# Tests for the correction of a score for a covariate

* Four answers with equal weights, qualities `0, 1, 3, 4` and lengths `0, 2, 2, 4`, and no noise:
  `Cov(Q, L) = 2` and `Var L = 2`, so the slope is `β + 1` for every taste `β` and the corrected
  score is the quality minus the length; a perfect judge (`β = 0`) corrected ranks the answer of
  quality `0` and length `0` above the better answer of quality `1` and length `2`.
* Qualities `0, 1, 1, 0`, uncorrelated with the lengths: the slope is exactly `β`.
* Adding the extra lengths `1, 0, 1, 0` alone: the slope of the difference of the scores is `β`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open MathlibExt.Probability.Statistics.CorrectionForACovariate

namespace MathlibExtTest.Probability.Statistics.CorrectionForACovariate

/-! ### The uniform law on four answers -/

-- The uniform law on four answers.
@[nolint docBlame]
private noncomputable def P : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ • Measure.count

-- The uniform law is a probability measure.
private instance : IsProbabilityMeasure P := by
  refine ⟨?_⟩
  rw [P, smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

-- The mean under the uniform law.
private theorem integral_P (f : Fin 4 → ℝ) : ∫ x, f x ∂P = (∑ x, f x) / 4 := by
  rw [P, integral_smul_measure, integral_count]
  simp [ENNReal.toReal_inv]
  ring

-- The covariance under the uniform law.
private theorem cov_P (f g : Fin 4 → ℝ) :
    cov[f, g; P] = (∑ x, f x * g x) / 4 - (∑ x, f x) / 4 * ((∑ x, g x) / 4) := by
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  change ∫ x, f x * g x ∂P - (∫ x, f x ∂P) * ∫ x, g x ∂P = _
  rw [integral_P, integral_P, integral_P]

-- The variance under the uniform law.
private theorem var_P (f : Fin 4 → ℝ) :
    Var[f; P] = (∑ x, f x * f x) / 4 - (∑ x, f x) / 4 * ((∑ x, f x) / 4) := by
  rw [← covariance_self (measurable_of_finite f).aemeasurable, cov_P]

/-! ### The example -/

-- Qualities of the four answers.
@[nolint docBlame]
private noncomputable def Q₄ : Fin 4 → ℝ := ![0, 1, 3, 4]

-- Lengths of the four answers.
@[nolint docBlame]
private noncomputable def L₄ : Fin 4 → ℝ := ![0, 2, 2, 4]

-- The covariance of quality and length is `2`.
private theorem cov₄ : cov[Q₄, L₄; P] = 2 := by
  rw [cov_P]
  simp [Fin.sum_univ_four, Q₄, L₄]
  norm_num

-- The variance of the length is `2`.
private theorem var₄ : Var[L₄; P] = 2 := by
  rw [var_P]
  simp [Fin.sum_univ_four, L₄]
  norm_num

-- For every taste `β` of the judge, the slope of the score on the length is `β + 1`.
example (β : ℝ) : cov[fun ω ↦ Q₄ ω + β * L₄ ω + 0, L₄; P] / Var[L₄; P] = β + 1 := by
  have h := (slope_eq_add_cov_div (μ := P) (Q := Q₄) (L := L₄) (ε := fun _ ↦ 0)
    MemLp.of_discrete MemLp.of_discrete MemLp.of_discrete (by simp)
    (by rw [var₄]; norm_num) β).1
  rw [h, cov₄, var₄]
  norm_num

-- For every taste `β`, the corrected score is the quality minus the length.
example (β : ℝ) (ω : Fin 4) :
    (Q₄ ω + β * L₄ ω + 0) - cov[fun ω ↦ Q₄ ω + β * L₄ ω + 0, L₄; P] / Var[L₄; P] * L₄ ω =
      Q₄ ω - L₄ ω := by
  have h := (corrected_eq (μ := P) (Q := Q₄) (L := L₄) (ε := fun _ ↦ 0)
    MemLp.of_discrete MemLp.of_discrete MemLp.of_discrete (by simp)
    (by rw [var₄]; norm_num) β).1 ω
  rw [h, cov₄, var₄]
  norm_num

-- A perfect judge (`β = 0`): after the correction, the answer of quality `0` and length `0`
-- beats the better answer of quality `1` and length `2`, since `1 < 1 · 2`.
example :
    let b := cov[fun ω ↦ Q₄ ω + 0 * L₄ ω + 0, L₄; P] / Var[L₄; P]
    1 + 0 * 2 - b * 2 < 0 + 0 * 0 - b * 0 := by
  have h := (corrected_lt_iff (μ := P) (Q := Q₄) (L := L₄) (ε := fun _ ↦ 0)
    MemLp.of_discrete MemLp.of_discrete MemLp.of_discrete (by simp)
    (by rw [var₄]; norm_num) 0 (q₁ := 0) (q₂ := 1) (l₁ := 0) (l₂ := 2) (by norm_num)).1
  refine h.2 ?_
  rw [cov₄, var₄]
  norm_num

/-! ### Uncorrelated quality and length -/

-- Qualities uncorrelated with the lengths of the example.
@[nolint docBlame]
private noncomputable def Q₀ : Fin 4 → ℝ := ![0, 1, 1, 0]

-- With `Cov(Q, L) = 0` the slope is exactly the taste `β` of the judge.
example (β : ℝ) : cov[fun ω ↦ Q₀ ω + β * L₄ ω + 0, L₄; P] / Var[L₄; P] = β := by
  have h := (slope_eq_add_cov_div (μ := P) (Q := Q₀) (L := L₄) (ε := fun _ ↦ 0)
    MemLp.of_discrete MemLp.of_discrete MemLp.of_discrete (by simp)
    (by rw [var₄]; norm_num) β).2.1
  refine h.2 ?_
  rw [cov_P]
  simp [Fin.sum_univ_four, Q₀, L₄]
  norm_num

/-! ### Adding length alone -/

-- Extra length added to the answers.
@[nolint docBlame]
private noncomputable def D₄ : Fin 4 → ℝ := ![1, 0, 1, 0]

-- Adding the extra length `D` alone, the slope of the difference of the scores on `D` is `β`,
-- whatever the qualities and lengths.
example (β : ℝ) :
    cov[fun ω ↦ (Q₄ ω + β * (L₄ ω + D₄ ω) + 0) - (Q₄ ω + β * L₄ ω + 0), D₄; P] / Var[D₄; P] =
      β :=
  slope_of_added_length (μ := P) Q₄ L₄ (ε₀ := fun _ ↦ 0) (ε₁ := fun _ ↦ 0) MemLp.of_discrete
    MemLp.of_discrete MemLp.of_discrete (by simp) (by simp)
    (by rw [var_P]; simp [Fin.sum_univ_four, D₄]; norm_num) β

end MathlibExtTest.Probability.Statistics.CorrectionForACovariate
