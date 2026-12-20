/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IIDOrderProbability
public import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-!
# Tests for comparing two i.i.d. random variables with values in `{0, …, w - 1}`
-/

@[expose] public section

namespace MathlibExtTest.Probability.IIDOrderProbability

open MeasureTheory ProbabilityTheory

/-! ### Ordered sums of products of weights -/

/-- The uniform weights on `{0, 1}` give the ordered sum `1/4 + 1/4 + 1/4 = 3/4`. -/
theorem sum_le_uniform_two : ∑ i : Fin 2, ∑ j with j ≤ i, (1 / 2 : ℝ) * (1 / 2) = 3 / 4 := by
  simp only [Finset.sum_filter, Fin.sum_univ_two, Fin.isValue]
  norm_num

/-- The bound is attained by the uniform weights on `{0, 1}`: it reads `3/4 ≤ 3/4`. -/
example : (1 / 2 + 1 / (2 * (2 : ℕ)) : ℝ) ≤ ∑ i : Fin 2, ∑ j with j ≤ i, (1 / 2 : ℝ) * (1 / 2) :=
  half_add_le_sum_mul_of_le (fun _ => 1 / 2) (by norm_num)

/-- The constant `1/2 + 1/(2w)` cannot be raised to `1/2 + 1/w`: at the uniform weights on
`{0, 1}` the ordered sum is `3/4 < 1`. -/
example : ¬ ((1 / 2 + 1 / (2 : ℕ) : ℝ) ≤ ∑ i : Fin 2, ∑ j with j ≤ i, (1 / 2 : ℝ) * (1 / 2)) := by
  rw [sum_le_uniform_two]
  norm_num

/-- Counting only the pairs `j < i` would give `1/4` at the uniform weights on `{0, 1}`. -/
example : ∑ i : Fin 2, ∑ j with j < i, (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by
  simp only [Finset.sum_filter, Fin.sum_univ_two, Fin.isValue]
  norm_num

/-- The point mass at `0` gives the ordered sum `1`, exceeding the bound `3/4`. -/
example : ∑ i : Fin 2, ∑ j with j ≤ i, (![1, 0] i : ℝ) * ![1, 0] j = 1 := by
  simp only [Finset.sum_filter, Fin.sum_univ_two, Fin.isValue]
  norm_num

/-- Weights with a negative entry, `(2, -1)`, also satisfy the bound: the ordered sum is
`4 - 2 + 1 = 3`. -/
example : (1 / 2 + 1 / (2 * (2 : ℕ)) : ℝ) ≤
    ∑ i : Fin 2, ∑ j with j ≤ i, (![2, -1] i : ℝ) * ![2, -1] j :=
  half_add_le_sum_mul_of_le ![2, -1] (by simp [Fin.sum_univ_two]; norm_num)

/-! ### Two independent uniform bits -/

/-- The uniform law on `{0, 1}`. -/
noncomputable def bitLaw : Measure (Fin 2) := uniformOn Set.univ

instance : IsProbabilityMeasure bitLaw := by
  unfold bitLaw
  infer_instance

/-- The two coordinates of a pair of independent uniform bits are independent. -/
theorem indepFun_fst_snd_bitLaw :
    IndepFun (Prod.fst : Fin 2 × Fin 2 → Fin 2) Prod.snd (bitLaw.prod bitLaw) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  rw [show (fun ω : Fin 2 × Fin 2 => (ω.1, ω.2)) = id from rfl, Measure.map_id,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]

/-- The two coordinates of a pair of independent uniform bits have the same law. -/
theorem identDistrib_fst_snd_bitLaw :
    IdentDistrib (Prod.fst : Fin 2 × Fin 2 → Fin 2) Prod.snd (bitLaw.prod bitLaw)
      (bitLaw.prod bitLaw) :=
  ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by
    rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]⟩

/-- For two independent uniform bits `X = ω.1` and `Y = ω.2`, `Pr[X ≥ Y] ≥ 3/4`. -/
example : (1 / 2 + 1 / (2 * (2 : ℕ)) : ℝ) ≤ (bitLaw.prod bitLaw).real {ω | ω.2 ≤ ω.1} :=
  IndepFun.half_add_le_measureReal_le indepFun_fst_snd_bitLaw identDistrib_fst_snd_bitLaw

end MathlibExtTest.Probability.IIDOrderProbability
