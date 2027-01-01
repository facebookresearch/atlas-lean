/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumsOrProductsDistinctElements
import Mathlib.Data.Int.Interval

/-! Tests for sums or products of distinct elements (Erdős Problem 53). -/

open MathlibExt.NumberTheory.SumsOrProductsDistinctElementsErdosProblem53Wanted

-- The empty subset gives neither the sum `0` nor the product `1`.
example : sumsAndProducts ∅ = ∅ := by decide

-- An integer that is both a sum and a product, or arises from several subsets, counts once.
example : sumsAndProducts {2, 3, 5} = {2, 3, 5, 6, 7, 8, 10, 15, 30} := by decide

-- Zero and negative members are allowed, and this set of three integers gives nothing new.
example : sumsAndProducts {-1, 0, 1} = {-1, 0, 1} := by decide

-- So the lower bound fails for some small sets.
example : ¬ ∀ A : Finset ℤ, A.card ^ 2 ≤ (sumsAndProducts A).card :=
  fun h => absurd (h {-1, 0, 1}) (by decide)

-- The sums of distinct members of `{1, …, n}` are at most `n ^ 2`, so here products are needed.
example (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, n ^ k ≤ (sumsAndProducts (Finset.Icc 1 (n : ℤ))).card := by
  obtain ⟨N, hN⟩ := sumsOrProductsPolynomialGrowth_holds k
  exact ⟨N, fun n hn => by simpa using hN (Finset.Icc 1 (n : ℤ)) (by simpa using hn)⟩

-- The products of distinct members of `{1, 2, …, 2 ^ (n - 1)}` are powers of two up to
-- `2 ^ (n ^ 2)`, so here sums are needed.
example (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
    n ^ k ≤ (sumsAndProducts ((Finset.range n).image fun i => (2 : ℤ) ^ i)).card := by
  obtain ⟨N, hN⟩ := sumsOrProductsPolynomialGrowth_holds k
  refine ⟨N, fun n hn => ?_⟩
  have hcard : ((Finset.range n).image fun i => (2 : ℤ) ^ i).card = n := by
    rw [Finset.card_image_of_injective _ (Int.pow_right_injective (by decide)),
      Finset.card_range]
  have h := hN _ (hn.trans_eq hcard.symm)
  rwa [hcard] at h
