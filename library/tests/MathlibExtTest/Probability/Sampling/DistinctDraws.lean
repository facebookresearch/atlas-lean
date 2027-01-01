/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Sampling.DistinctDraws

/-!
# Tests for estimates from the distinct units of several draws

Three units with probabilities `1/2, 3/10, 1/5` and values `1, 0, 1`, so that the target is
`7/10`, and two draws.

* The units are drawn with probabilities `3/4, 51/100, 9/25`, and the first and the third are both
  drawn with probability `1/5`.
* The covered part falls short of the target by `253/1000` on average, and never exceeds it.
* The reweighted estimate has mean `7/10` and variance at most `139/900`; the mean of the two
  values has variance `21/200`.
* With values all equal to one, the mean of the values is always `1`, and the reweighted estimate
  has a positive variance.
* With one right answer of probability `1/2` and two draws, the variances are `1/12` for the
  reweighted estimate and `1/8` for the mean of the values.

Every hypothesis of the statements is proved.
-/

open Finset MathlibExt.Probability.FiniteProbability MathlibExt.Probability.Sampling.DistinctDraws

namespace MathlibExtTest.Probability.Sampling.DistinctDraws

/-- The probabilities of the three units. -/
noncomputable def law : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]

/-- The values of the three units. -/
noncomputable def val : Fin 3 → ℝ := ![1, 0, 1]

/-- The probabilities are nonnegative. -/
theorem law_nonneg (y : Fin 3) : 0 ≤ law y := by
  fin_cases y <;> norm_num [law]

/-- The probabilities sum to one. -/
theorem law_sum : ∑ y, law y = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [law]

/-- The values are nonnegative. -/
theorem val_nonneg (y : Fin 3) : 0 ≤ val y := by
  fin_cases y <;> norm_num [val]

/-- The target is `7/10`. -/
theorem target : ∑ y, law y * val y = 7 / 10 := by
  rw [Fin.sum_univ_three]
  norm_num [law, val]

/-- **Inclusion probabilities with two draws.** The units are drawn with probabilities `3/4`,
`51/100` and `9/25`, and the first and the third are both drawn with probability `1/5`. -/
theorem inclusion :
    drawnProb law 2 0 = 3 / 4 ∧ drawnProb law 2 1 = 51 / 100 ∧ drawnProb law 2 2 = 9 / 25 ∧
      expectation (fun ω : Fin 2 → Fin 3 => ∏ i, law (ω i))
        (fun ω => if (0 : Fin 3) ∈ univ.image ω ∧ (2 : Fin 3) ∈ univ.image ω then 1 else 0) =
        1 / 5 := by
  refine ⟨by norm_num [drawnProb, law], by norm_num [drawnProb, law],
    by norm_num [drawnProb, law], ?_⟩
  rw [((drawn_probabilities law_sum 2 0 2).2 (by decide))]
  norm_num [law]

/-- **The covered part.** On average it falls short of the target by `253/1000`, and it never
exceeds the target. -/
theorem covered :
    (∀ ω : Fin 2 → Fin 3, coveredPart law val ω ≤ 7 / 10) ∧
      7 / 10 - expectation (fun ω : Fin 2 → Fin 3 => ∏ i, law (ω i)) (coveredPart law val) =
        253 / 1000 := by
  refine ⟨fun ω => target ▸ coveredPart_le law_nonneg val_nonneg ω, ?_⟩
  rw [← target, expectation_coveredPart law_sum, Fin.sum_univ_three]
  norm_num [law, val]

/-- **The reweighted estimate.** Its mean is the target `7/10` and its variance is at most
`139/900`, while the mean of the two values has variance `21/200`. -/
theorem reweighted_two :
    expectation (fun ω : Fin 2 → Fin 3 => ∏ i, law (ω i)) (reweighted law val) = 7 / 10 ∧
      variance (fun ω : Fin 2 → Fin 3 => ∏ i, law (ω i)) (reweighted law val) ≤ 139 / 900 ∧
      variance (fun ω : Fin 2 → Fin 3 => ∏ i, law (ω i))
        (fun ω => sampleMean fun k => val (ω k)) = 21 / 200 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [expectation_reweighted law_nonneg law_sum val (by norm_num), target]
  · refine (variance_reweighted_le law_nonneg law_sum val_nonneg 2).trans (le_of_eq ?_)
    rw [Fin.sum_univ_three]
    norm_num [law, val]
  · rw [variance_sampleMean_draws law_sum val 2, variance_eq_sub law_sum]
    simp only [expectation, Fin.sum_univ_three]
    norm_num [law, val]

/-- **All values equal to one.** The mean of the values is always `1`, while the reweighted
estimate has a positive variance. -/
theorem all_one :
    (∀ ω : Fin 2 → Fin 3, (sampleMean fun k => (fun _ : Fin 3 => (1 : ℝ)) (ω k)) = 1) ∧
      0 < variance (fun ω : Fin 2 → Fin 3 => ∏ i, law (ω i)) (reweighted law fun _ => 1) :=
  all_right law_nonneg law_sum le_rfl (y := 0) (z := 1) (by decide) (by norm_num [law])
    (by norm_num [law])

/-- One right answer of probability `1/2` among two units. -/
noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- **One right answer of probability `1/2`, two draws.** The reweighted estimate has variance
`1/12`, below the variance `1/8` of the mean of the values. -/
theorem one_answer :
    variance (fun ω : Fin 2 → Fin 2 => ∏ i, half (ω i))
        (reweighted half fun y => if y = 0 then 1 else 0) = 1 / 12 ∧
      variance (fun ω : Fin 2 → Fin 2 => ∏ i, half (ω i))
        (fun ω => sampleMean fun k => (fun y : Fin 2 => if y = 0 then (1 : ℝ) else 0) (ω k)) =
        1 / 8 := by
  have h0 : ∀ y, 0 ≤ half y := fun y => by fin_cases y <;> norm_num [half]
  have h1 : ∑ y, half y = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [half]
  obtain ⟨hH, hM, -, -⟩ := one_right_answer h0 h1 0 (fun y => if y = 0 then 1 else 0)
    (fun y => rfl) (n := 2) (by norm_num)
  rw [hH, hM]
  norm_num [half]

end MathlibExtTest.Probability.Sampling.DistinctDraws
