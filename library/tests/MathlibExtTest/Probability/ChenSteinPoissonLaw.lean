/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ChenSteinPoissonLaw

namespace MathlibExtTest.Probability.ChenSteinPoissonLaw

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open ProbabilityTheory.ChenStein
open WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

/-- A fair coin. -/
private noncomputable def P : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

private instance instIsProbabilityMeasureP : IsProbabilityMeasure P where
  measure_univ := by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

-- Indicators 0 and 1 occur on heads (`true`), indicator 2 on tails: the count is 2 or 1.
private def X (a : Fin 3) (ω : Bool) : ℕ :=
  if (if a = 2 then !ω else ω) then 1 else 0

private def B (a : Fin 3) : Set (Fin 3) := {a}

private theorem pr_eq (a : Fin 3) : pr P X a = (2 : ℝ≥0∞)⁻¹ := by
  simp only [pr, P, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  by_cases ha : a = 2 <;> simp [X, ha, smul_eq_mul]

private theorem setting : BernoulliSetting P X B where
  nonempty := inferInstance
  measurable a := measurable_of_countable (X a)
  le_one a ω := by by_cases ha : a = 2 <;> cases ω <;> simp [X, ha]
  pos a := by
    change 0 < pr P X a
    rw [pr_eq]
    simp
  sum_ne_top := by
    change (∑' a : Fin 3, pr P X a) ≠ ⊤
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun a _ => by rw [pr_eq]; simp
  mem _ := Set.mem_singleton _

/-! The count `W` is two on heads and one on tails. -/

private theorem W_true : W X true = 2 := by
  simp [W, tsum_fintype, Fin.sum_univ_three, X, one_add_one_eq_two]

private theorem W_false : W X false = 1 := by
  simp [W, tsum_fintype, X]

/-! The mean of the count is `λ = 3/2`, and `b₁ = ∑_α p_α² = 3/4` while `b₂ = 0`, as each
neighbourhood is a singleton. -/

private theorem lam_eq : lam P X = 3 / 2 := by
  rw [lam, tsum_fintype]
  simp only [pr_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

private theorem b₁_eq : b₁ P X B = 3 / 4 := by
  have h : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  simp [b₁, B, pr_eq, tsum_fintype, h, div_eq_mul_inv]

private theorem b₂_eq : b₂ P X B = 0 := by
  simp [b₂, B]

/-! The law of the count is uniform on `{1, 2}`. -/

example :
    lawWToNat P X = (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 := by
  have hm : Measurable fun ω => (W X ω).toNat := measurable_of_countable _
  rw [lawWToNat, P, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac, Measure.map_dirac, W_true, W_false]
  simp

/-! **Theorem 1** on this example: the law of the count, uniform on `{1, 2}`, is within
`2 [(3/4)(1 - e^{-3/2})/(3/2) + b₃' (1 ∧ 1.4 (3/2)^{-1/2})]` of the Poisson law of mean `3/2`. -/

example : ENNReal.ofReal (tvDist (lawWToNat P X) (poissonMeasure (3 / 2 : ℝ).toNNReal)) ≤
    2 * (3 / 4 * ENNReal.ofReal ((1 - Real.exp (-(3 / 2))) / (3 / 2)) +
      b₃' P X B * ENNReal.ofReal (min 1 (1.4 / Real.sqrt (3 / 2)))) := by
  have h := (tvDist_lawWToNat_poisson_le P X B setting).1
  rwa [b₁_eq, b₂_eq, lam_eq, add_zero] at h

/-! The second inequality of Theorem 1 then gives the cruder bound `2 (3/4 + b₃)`. -/

example : ENNReal.ofReal (tvDist (lawWToNat P X) (poissonMeasure (3 / 2 : ℝ).toNNReal)) ≤
    2 * (3 / 4 + b₃ P X B) := by
  obtain ⟨h₁, h₂⟩ := tvDist_lawWToNat_poisson_le P X B setting
  have h := h₁.trans h₂
  rwa [b₁_eq, b₂_eq, lam_eq, add_zero] at h

end MathlibExtTest.Probability.ChenSteinPoissonLaw
