/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.RealSumProductExponent

/-! # Tests for the real sum-product exponent -/

open MathlibExt.Combinatorics.RealSumProductExponentWanted
open scoped Pointwise

example : sumProductRatio ∅ = 0 := by
  simp [sumProductRatio_eq]

example (x : ℝ) : sumProductRatio {x} = 0 := by
  simp [sumProductRatio_eq]

-- The sums of 0 and 1 give three distinct values, and their products give two.
example : sumProductMaxCard {0, 1} = 3 := by
  let A : Finset ℝ := {0, 1}
  have hs : A + A = {0, 1, 2} := by
    ext x
    simp [A, Finset.mem_add, eq_comm, one_add_one_eq_two, or_assoc]
  have hp : A * A = A := by
    ext x
    simp [A, Finset.mem_mul, eq_comm]
  rw [sumProductMaxCard_eq, ← show A = {0, 1} from rfl, hs, hp]
  norm_num [A, Finset.card_insert_of_notMem]

example : sumProductExponent ∈ Set.Icc (1 : ℝ) 2 :=
  ⟨(by norm_num : (1 : ℝ) ≤ 4 / 3).trans sumProductExponent_mem_Icc_four_thirds_two.1,
    sumProductExponent_mem_Icc_four_thirds_two.2⟩

-- The same constant works on singletons, which forces it to be at most one.
example (ε : ℝ) (hε : 0 < ε) :
    ∃ K ∈ Set.Ioc (0 : ℝ) 1, ∀ A : Finset ℝ, A.Nonempty →
      K * (A.card : ℝ) ^ (sumProductExponent - ε) ≤ sumProductMaxCard A := by
  obtain ⟨K, hK, hbound⟩ := (isGreatest_hasUniformSumProductLowerGrowth.1 :
    HasUniformSumProductLowerGrowth sumProductExponent).exists_constant hε
  refine ⟨K, ⟨hK, ?_⟩, hbound⟩
  simpa [sumProductMaxCard_eq] using hbound {0} (Finset.singleton_nonempty _)

example {s : ℝ} (hs : sumProductExponent < s) : ¬ HasUniformSumProductLowerGrowth s :=
  fun h => hs.not_ge (isGreatest_hasUniformSumProductLowerGrowth.2 h)

-- Every set of sufficiently large cardinality beats any fixed exponent below 4/3.
example {t : ℝ} (ht : t < 4 / 3) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ, A.card = n → t < sumProductRatio A := by
  have hlt : t < sumProductExponent := ht.trans_le sumProductExponent_mem_Icc_four_thirds_two.1
  rw [sumProductExponent_eq_liminf_add_two, Filter.liminf_nat_add sumProductLevelMinimum 2] at hlt
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt sumProductLevelMinimum_isBoundedUnder_ge]
    with n hn A hA
  exact hn.trans_le (hA ▸ sumProductLevelMinimum_le_sumProductRatio A)

-- For A = {1, 3}, verify the finite 5/4 inequality (with constant 1) by taking fourth powers.
example :
    let A : Finset ℝ := {1, 3}
    A.card ^ 5 ≤ (max (A + A).card (A * A).card) ^ 4 := by
  intro A
  have hs : A + A = {2, 4, 6} := by
    ext y
    simp only [A, Finset.mem_add, Finset.mem_insert, Finset.mem_singleton,
      or_and_right, and_or_left, exists_or, exists_eq_left]
    norm_num [or_assoc, eq_comm]
  have hp : A * A = {1, 3, 9} := by
    ext y
    simp only [A, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton,
      or_and_right, and_or_left, exists_or, exists_eq_left]
    norm_num [or_assoc, eq_comm]
  rw [hs, hp]
  norm_num [A, Finset.card_insert_of_notMem]

example : elekesLowerBound := elekesLowerBound_holds
