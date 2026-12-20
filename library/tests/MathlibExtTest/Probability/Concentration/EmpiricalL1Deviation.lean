/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.EmpiricalL1Deviation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the L¹ deviation of the empirical distribution

The sample `0, 0, 1, 2` of three cells has empirical frequencies `1/2, 1/4, 1/4`. Its `L¹`
distance to `1/3, 1/2, 1/6` is `1/6 + 1/4 + 1/12 = 1/2` (the signed differences sum to `0`, so
the absolute values matter), its distance to its own frequencies is `0`, and an empty sample is
at distance `∑ a, |q a|` from `q`. The one-sided identity is checked on the same vectors, and the
deviation inequality is instantiated for coordinate projections of a product measure, which
satisfy its independence and law hypotheses.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Concentration.EmpiricalL1Deviation

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.EmpiricalL1Deviation

/-- The sample `0, 0, 1, 2` of four draws from three cells. -/
def x4 : Fin 4 → Fin 3 := ![0, 0, 1, 2]

private theorem empFreq_x4 :
    empFreq x4 0 = 1 / 2 ∧ empFreq x4 1 = 1 / 4 ∧ empFreq x4 2 = 1 / 4 := by
  have h0 : #{i | x4 i = 0} = 2 := by decide
  have h1 : #{i | x4 i = 1} = 1 := by decide
  have h2 : #{i | x4 i = 2} = 1 := by decide
  simp only [empFreq, h0, h1, h2]
  norm_num

-- The `L¹` distance to `1/3, 1/2, 1/6`: the absolute differences `1/6, 1/4, 1/12` add to `1/2`,
-- while the signed differences add to `0`.
example : empiricalL1Dist x4 ![1 / 3, 1 / 2, 1 / 6] = 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := empFreq_x4
  simp only [empiricalL1Dist, Fin.sum_univ_three, h0, h1, h2]
  norm_num [abs_of_nonneg, abs_of_nonpos]

example : empiricalL1Dist x4 ![1 / 3, 1 / 2, 1 / 6] ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := empFreq_x4
  simp only [empiricalL1Dist, Fin.sum_univ_three, h0, h1, h2]
  norm_num [abs_of_nonneg, abs_of_nonpos]

-- The distance from a sample to its own empirical frequencies is `0`.
example : empiricalL1Dist x4 ![1 / 2, 1 / 4, 1 / 4] = 0 := by
  obtain ⟨h0, h1, h2⟩ := empFreq_x4
  simp only [empiricalL1Dist, Fin.sum_univ_three, h0, h1, h2]
  norm_num

-- An empty sample has all empirical frequencies `0`, so its distance to `q` is `∑ a, |q a|`.
example : empiricalL1Dist (Fin.elim0 : Fin 0 → Fin 3) ![1 / 3, -1 / 2, 1 / 6] = 1 := by
  simp only [empiricalL1Dist, empFreq, Fin.sum_univ_three, Finset.univ_eq_empty,
    Finset.filter_empty, Finset.card_empty, CharP.cast_eq_zero, zero_div]
  norm_num [abs_of_nonneg, abs_of_nonpos]

-- The one-sided identity on `u = 1/2, 1/4, 1/4` and `v = 1/3, 1/2, 1/6`: the cells with
-- `v a < u a` are `0` and `2`, with excesses `1/6` and `1/12`.
example :
    ∑ a, |(![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) a - (![1 / 3, 1 / 2, 1 / 6] : Fin 3 → ℝ) a| =
      2 * (1 / 6 + 1 / 12) := by
  rw [sum_abs_sub_eq_two_mul_sum_filter _ _ (by simp [Fin.sum_univ_three]; norm_num)]
  have hA : ({a | (![1 / 3, 1 / 2, 1 / 6] : Fin 3 → ℝ) a < (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) a} :
      Finset (Fin 3)) = {0, 2} := by
    ext a
    fin_cases a <;> simp <;> norm_num
  rw [hA, Finset.sum_pair (by decide)]
  norm_num

-- The deviation inequality for the coordinates of a product of copies of any probability
-- measure on three cells.
example (n : ℕ) (ν : Measure (Fin 3)) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => ν).real
        {ω | ε ≤ empiricalL1Dist (fun i => ω i) fun a => ν.real {a}} ≤
      2 ^ 3 * Real.exp (-(n * ε ^ 2 / 2)) := by
  have h := measureReal_le_empiricalL1Dist_le (μ := Measure.pi fun _ : Fin n => ν)
    (X := fun i ω => ω i) (fun i => (measurePreserving_eval (fun _ => ν) i).hasLaw)
    (iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id) hε
  simpa using h

-- The sample-size form at `ε = 1`, `ζ = 1/2`: `n ≥ 2 * (3 + log 2)` draws suffice.
example (n : ℕ) (hn : 2 * (3 + Real.log (1 / (1 / 2))) / 1 ^ 2 ≤ (n : ℝ)) (ν : Measure (Fin 3))
    [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin n => ν).real
        {ω | 1 ≤ empiricalL1Dist (fun i => ω i) fun a => ν.real {a}} ≤ 1 / 2 := by
  refine measureReal_le_empiricalL1Dist_le_of_le (μ := Measure.pi fun _ : Fin n => ν)
    (X := fun i ω => ω i) (fun i => (measurePreserving_eval (fun _ => ν) i).hasLaw)
    (iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id) one_pos (by norm_num) ?_
  simpa using hn

end MathlibExtTest.Probability.Concentration.EmpiricalL1Deviation
