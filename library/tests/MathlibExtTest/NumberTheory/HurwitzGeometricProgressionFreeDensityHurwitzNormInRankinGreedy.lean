/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeDensityHurwitzNormInRankinGreedy

/-!
# Checks on the Rankin norm density
-/

open MetaMathlibExt

-- Through two ternary places, the allowed exponents at two are 0, 1, 3 and 4.
example : (∑ k ∈ Finset.range 9 with 2 ∉ Nat.digits 3 k, 1 / (4 : ℚ) ^ k) =
    ∏ i ∈ Finset.range 2, (1 + 1 / (4 : ℚ) ^ (3 ^ i)) := by
  norm_num [Finset.sum_filter, Finset.sum_range_succ, Finset.prod_range_succ,
    Nat.digits_of_two_le_of_pos]

private theorem proportion_mem_unitInterval {α : Type*} (A S : Set α) :
    ((A ∩ S).ncard : ℝ) / S.ncard ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases S.finite_or_infinite with h | h
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_right h))
      (Nat.cast_nonneg _)
  · simp [h.ncard]

-- The explicit product is a density, even though its odd-prime factors contain subtractions.
example : (∏' i : ℕ, (1 + 1 / (4 : ℝ) ^ (3 ^ i))) * (6 / Real.pi ^ 2) *
    (∏' p : {p : ℕ // p.Prime ∧ 2 < p},
      ((∏' i : ℕ, (1 + 1 / ((p : ℕ) : ℝ) ^ (3 ^ i))) -
        (∏' i : ℕ, (1 + 1 / (((p : ℕ) : ℝ) ^ 2) ^ (3 ^ i))) / ((p : ℕ) : ℝ))) ∈
      Set.Icc (0 : ℝ) 1 :=
  (isClosed_Icc (a := (0 : ℝ)) (b := 1)).mem_of_tendsto density_hurwitz_norm_in_rankin_greedy
    (Filter.Eventually.of_forall fun _ => proportion_mem_unitInterval _ _)
