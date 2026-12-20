/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.BoundedSubsetSumsComputations
import MathlibExt.Combinatorics.Additive.BoundedSubsetSumsMixedSign

open MetaMathlibExt

-- The singletons give -1, 1, 2; the pairs give 0, 1, 3.
example : boundedSubsetSums 1 1 ({-1, 1, 2} : Finset ℤ) = {-1, 0, 1, 2, 3} := by
  rw [boundedSubsetSums_one_one_neg_one_one_two]

-- The paper's second case gives 5. The explicit sums verify both the bound and its attainment.
example : mixedSignSubsetSumBound 1 2 1 1 ≤
    (boundedSubsetSums 1 1 ({-1, 1, 2} : Finset ℤ)).card := by
  rw [mixedSignSubsetSumBound_one_two_one_one, boundedSubsetSums_one_one_neg_one_one_two]
  decide

example : ∃ A : Finset ℤ, 0 ∉ A ∧ (A.filter (· < 0)).card = 1 ∧ (A.filter (0 < ·)).card = 2 ∧
    ((boundedSubsetSums 1 1 A).card : ℤ) = mixedSignSubsetSumBound 1 2 1 1 := by
  refine ⟨{-1, 1, 2}, by decide, by decide, by decide, ?_⟩
  rw [mixedSignSubsetSumBound_one_two_one_one, boundedSubsetSums_one_one_neg_one_one_two]
  decide

-- A client can bound a different set without enumerating its sums.
example : 5 ≤ ((boundedSubsetSums 1 1 ({-2, 3, 8} : Finset ℤ)).card : ℤ) := by
  rw [← mixedSignSubsetSumBound_one_two_one_one]
  exact (card_boundedSubsetSums_ge_mixedSign 1 2 1 1
    (by decide) (by decide) (by decide) (by decide)).1 {-2, 3, 8}
    (by decide) (by decide) (by decide)

private def cutoffFixture : Finset ℤ := {-3, -2, -1, 1, 2, 3, 4}

-- The singleton and distinct-pair sums fill the interval from -3 + -2 to 3 + 4.
example : boundedSubsetSums 1 5 cutoffFixture = Finset.Icc (-5) 7 ∧
    (boundedSubsetSums 1 5 cutoffFixture).card = 13 := by
  rw [boundedSubsetSums_one_eq_union_offDiag _ _ (by decide)]
  decide

-- The upper cutoff is 2; the two penalties are 3 and 1, leaving 10 + 6 + 1 - 3 - 1 = 13.
example : (13 : ℤ) ≤ (boundedSubsetSums 1 5 cutoffFixture).card := by
  have h := (card_boundedSubsetSums_ge_mixedSign 3 4 1 5
    (by decide) (by decide) (by decide) (by decide)).1 cutoffFixture
    (by decide) (by decide) (by decide)
  rw [mixedSignSubsetSumBound_eq_of_cutoff_lt 3 4 1 5
    (by decide) (by decide) (by decide) (by decide)] at h
  exact h

-- Singletons (including zero) and distinct pairs (both with and without zero) give these sums.
example : boundedSubsetSums 1 1 ({-1, 0, 1} : Finset ℤ) = {-1, 0, 1} := by
  rw [boundedSubsetSums_one_eq_union_offDiag _ _ (by decide)]
  decide

example : ∃ A : Finset ℤ, 0 ∈ A ∧ (A.filter (· < 0)).card = 1 ∧ (A.filter (0 < ·)).card = 1 ∧
    ((boundedSubsetSums 1 1 A).card : ℤ) = mixedSignZeroSubsetSumBound 1 1 1 1 := by
  refine ⟨{-1, 0, 1}, by decide, by decide, by decide, ?_⟩
  rw [mixedSignZeroSubsetSumBound_one_one_one_one,
    boundedSubsetSums_one_eq_union_offDiag _ _ (by decide)]
  decide

private def zeroCutoffFixture : Finset ℤ := insert 0 cutoffFixture

-- At height two both ends lose terms. The distinct-pair extrema are -3 + -2 and 3 + 4.
set_option maxRecDepth 2048 in
example : boundedSubsetSums 1 6 zeroCutoffFixture = Finset.Icc (-5) 7 ∧
    ((boundedSubsetSums 1 6 zeroCutoffFixture).card : ℤ) = mixedSignZeroSubsetSumBound 3 4 1 6 := by
  rw [boundedSubsetSums_one_eq_union_offDiag _ _ (by decide),
    mixedSignZeroSubsetSumBound_eq_triangular 3 4 1 6
      (by decide) (by decide) (by decide) (by decide)]
  decide

-- A client with no upper cut and a lower cut of three: the bound is 3 + 1 + 1 - 1 = 4.
example : (4 : ℤ) ≤ (boundedSubsetSums 3 0 ({-2, 0, 3, 8} : Finset ℤ)).card := by
  have h := (card_boundedSubsetSums_ge_mixedSign_zero 1 2 3 0
    (by decide) (by decide) (by decide) (by decide)).1 {-2, 0, 3, 8}
    (by decide) (by decide) (by decide)
  rw [mixedSignZeroSubsetSumBound_eq_triangular 1 2 3 0
    (by decide) (by decide) (by decide) (by decide)] at h
  exact h

open scoped Pointwise

-- Allowing the full triple forces equal gaps on both sides of the padded zero.
example : ((boundedSubsetSums 1 0 ({-3, 3, 6} : Finset ℤ)).card : ℤ) =
    mixedSignSubsetSumBound 1 2 1 0 := by
  apply ((boundedSubsetSums_inverse_mixedSign {-3, 3, 6} 1 2 1 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    rfl rfl rfl).mpr
  exact ⟨3, by decide, by decide⟩

-- With just singletons and pairs the middle positive element need only be the sum
-- of the extremes. In particular it need not be the opposite of the negative element.
example : ((boundedSubsetSums 1 1 ({-2, 3, 5} : Finset ℤ)).card : ℤ) = 5 := by
  rw [← mixedSignSubsetSumBound_one_two_one_one]
  apply ((boundedSubsetSums_inverse_mixedSign {-2, 3, 5} 1 2 1 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
    rfl rfl rfl).mpr
  exact ⟨-2, 5, by decide, by decide, by decide, by decide⟩

-- At the first four-element case the same cutoff already forces a dilation.
example : ∃ d : ℤ, 0 < d ∧ ({-4, -2, 2, 4} : Finset ℤ) =
    d • (Finset.Icc (-2 : ℤ) 2).erase 0 := by
  apply ((boundedSubsetSums_inverse_mixedSign {-4, -2, 2, 4} 2 2 1 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
    (by decide)).mp
  rw [boundedSubsetSums_one_eq_union_offDiag _ _ (by decide)]
  decide
