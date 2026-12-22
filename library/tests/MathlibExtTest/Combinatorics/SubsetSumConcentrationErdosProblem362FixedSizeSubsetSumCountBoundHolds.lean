/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SubsetSumConcentrationErdosProblem362FixedSizeSubsetSumCountBoundHolds
import Mathlib.Tactic.NormNum

/-!
# Tests for concentration of fixed-size subset sums

The examples apply the same absolute constant to fixed-size sum collisions in sets with and
without zero.

Source: T. F. Bloom, Erdős Problems, Problem #362,
https://www.erdosproblems.com/362 (status PROVED (LEAN)); resolution: A. Sárközy and E. Szemerédi,
Über ein Problem von Erdős und Moser, Acta Arith. (1965), 205-208; G. Halász, Estimates for the
concentration function of combinatorial number theory and probability, Period. Math. Hungar. (1977),
197-211, erdosproblems.com/362: the first question answered by Sárközy and Szemerédi, the second by
Halász as a consequence of a multi-dimensional result.
-/

namespace MathlibExtTest.Combinatorics
namespace SubsetSumConcentrationErdosProblem362FixedSizeSubsetSumCountBoundHolds

open MathlibExt.Combinatorics.SubsetSumConcentrationErdosProblem362Wanted

example : ∃ C : ℝ, 2 ≤ C ∧ 3 ≤ C * 2 ^ 6 / (6 : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := fixedSizeSubsetSumCountBound_holds
  have hz := hC {0, 1, 2, 3} 2 3 (by simp)
  have hp := hC {1, 2, 3, 4, 5, 6} 3 10 (by simp)
  have count_zero :
      ((({0, 1, 2, 3} : Finset ℕ).powersetCard 2).filter fun S => ∑ n ∈ S, n = 3).card = 2 :=
    by decide
  have count_positive :
      ((({1, 2, 3, 4, 5, 6} : Finset ℕ).powersetCard 3).filter fun S => ∑ n ∈ S, n = 10).card = 3 :=
    by decide
  refine ⟨C, ?_, ?_⟩
  · norm_num [count_zero] at hz
    exact hz
  · simpa only [count_positive, show ({1, 2, 3, 4, 5, 6} : Finset ℕ).card = 6 by decide,
      Nat.cast_ofNat] using hp

end SubsetSumConcentrationErdosProblem362FixedSizeSubsetSumCountBoundHolds
end MathlibExtTest.Combinatorics
