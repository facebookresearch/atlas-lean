/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GeneralizedExtremeValue

/-! # Exact max-stability checks for all three shapes -/

open Real ProbabilityTheory WantedExt.Probability.GeneralizedExtremeValue

-- With four independent observations, positive shape 1/2 doubles the scale about the
-- lower endpoint -2. Both sides of the identity vanish on the entire excluded half-line.
example : ∃ G : StieltjesFunction ℝ, IsDistributionFunction G ∧ G (-2) = 0 ∧
    G 0 = exp (-1) ∧ ∀ x : ℝ, G (2 * x + 2) ^ 4 = G x := by
  obtain ⟨G, hd, h⟩ := generalizedExtremeValueDistribution 0 1 (1 / 2) one_pos
  have inside (x : ℝ) (hx : -2 < x) : G x = exp (-((1 + x / 2) ^ 2)⁻¹) := by
    have hi := (h x).1 (by norm_num) (by simp only [sub_zero, div_one]; linarith)
    rw [hi]; congr 1; norm_num [Real.rpow_neg (show 0 ≤ 1 + 1 / 2 * x by linarith)]
    ring
  have outside (x : ℝ) (hx : x ≤ -2) : G x = 0 := (h x).2.2.1 (by norm_num) (by simpa using hx)
  refine ⟨G, hd, outside _ le_rfl, by rw [inside 0 (by norm_num)]; norm_num, fun x ↦ ?_⟩
  by_cases hx : -2 < x
  · rw [inside _ (by linarith), inside x hx, ← Real.exp_nat_mul]; congr 1
    rw [show 1 + (2 * x + 2) / 2 = 2 * (1 + x / 2) by ring, mul_pow, mul_inv_rev]; ring
  · rw [outside _ (by linarith), outside x (le_of_not_gt hx)]; norm_num

-- Negative shape -1/2 has an upper endpoint instead. The rescaling contracts toward 2.
example : ∃ G : StieltjesFunction ℝ, IsDistributionFunction G ∧ G 2 = 1 ∧
    G 0 = exp (-1) ∧ ∀ x : ℝ, G (x / 2 + 1) ^ 4 = G x := by
  obtain ⟨G, hd, h⟩ := generalizedExtremeValueDistribution 0 1 (-1 / 2) one_pos
  have inside (x : ℝ) (hx : x < 2) : G x = exp (-((1 - x / 2) ^ 2)) := by
    rw [(h x).1 (by norm_num) (by simp only [sub_zero, div_one]; linarith)]
    congr 1; norm_num; ring
  have outside (x : ℝ) (hx : 2 ≤ x) : G x = 1 := (h x).2.2.2 (by norm_num) (by simpa using hx)
  refine ⟨G, hd, outside _ le_rfl, by rw [inside 0 (by norm_num)]; norm_num, fun x ↦ ?_⟩
  by_cases hx : x < 2
  · rw [inside _ (by linarith), inside x hx, ← Real.exp_nat_mul]; congr 1; ring
  · rw [outside _ (by linarith), outside x (le_of_not_gt hx), one_pow]

-- Gumbel needs only a translation, and unlike the other two has no finite endpoint.
example : ∃ G : StieltjesFunction ℝ, IsDistributionFunction G ∧ ∀ x : ℝ,
    0 < G x ∧ G x < 1 ∧ G (x + log 4) ^ 4 = G x := by
  obtain ⟨G, hd, h⟩ := generalizedExtremeValueDistribution 0 1 0 one_pos
  have e (x : ℝ) : G x = exp (-exp (-x)) := by simpa [gumbelCDF] using (h x).2.1 rfl
  refine ⟨G, hd, fun x ↦ ?_⟩; rw [e, e]
  refine ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (exp_pos _)), ?_⟩
  rw [← Real.exp_nat_mul, neg_add, Real.exp_add, Real.exp_neg (log 4), exp_log (by norm_num)]
  congr 1; ring
