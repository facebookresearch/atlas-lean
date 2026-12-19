/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ErdosProblem1026OptimalConstantOneHolds

/-!
# Tests for the optimal constant of Erdős Problem 1026

Corollaries of
`MathlibExt.Combinatorics.ErdosProblem1026Wanted.optimalConstantOne_holds`: the admissibility of
`1` (with an explicit `ε = 1 / 10`), the admissibility of the smaller constant `1 / 2`, the bound
`c ≤ 1` on every admissible constant, and the failure of admissibility for `c = 2`.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.ErdosProblem1026OptimalConstantOneHolds

open Filter MathlibExt.Combinatorics.ErdosProblem1026Wanted

/-- The constant `1` is admissible. -/
theorem test_one_mem : (1 : ℝ) ∈ admissibleConstants :=
  optimalConstantOne_holds.1

/-- With `ε = 1 / 10`: for all large `n`, every sequence of `n` distinct positive reals has a
monotone or antitone subsequence of sum at least `(9 / 10) / √n` times the total sum. -/
theorem test_one_mem_explicit :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Function.Injective x → (∀ i, 0 < x i) →
      ∃ S ∈ monotonicSubsequenceSums x, 9 / 10 / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S := by
  have h := optimalConstantOne_holds.1 (1 / 10) (by norm_num)
  have h910 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  rwa [h910] at h

/-- Every admissible constant is at most `1`. -/
theorem test_le_one {c : ℝ} (hc : c ∈ admissibleConstants) : c ≤ 1 :=
  optimalConstantOne_holds.2 hc

/-- The constant `2` is not admissible. -/
theorem test_two_not_mem : (2 : ℝ) ∉ admissibleConstants := fun h => by
  have := optimalConstantOne_holds.2 h
  norm_num at this

/-- Admissibility is inherited by smaller constants, so `1 / 2` is admissible. -/
theorem test_half_mem : (1 / 2 : ℝ) ∈ admissibleConstants := by
  intro ε hε
  filter_upwards [optimalConstantOne_holds.1 ε hε] with n hn x hx hpos
  obtain ⟨S, hS, hle⟩ := hn x hx hpos
  refine ⟨S, hS, le_trans ?_ hle⟩
  have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hpos i).le
  apply mul_le_mul_of_nonneg_right _ hsum
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end MathlibExtTest.Combinatorics.ErdosProblem1026OptimalConstantOneHolds
