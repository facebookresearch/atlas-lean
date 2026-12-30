/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.TruncatedProducts

open MathlibExt.NumberTheory.PrimeClusters Finset

-- The cutoff admits {2, 3} at product 6 but rejects {2, 5} at product 10.
example : {2, 3} ∈ shortSubsets {2, 3, 5} 6 ∧ {2, 5} ∉ shortSubsets {2, 3, 5} 6 := by
  decide

-- Each prime has four choices, including membership in neither subset.
example : (∑ _s ∈ ({2, 3} : Finset ℕ).powerset, ∑ _t ∈ ({2, 3} : Finset ℕ).powerset,
    ∏ _p ∈ ({2, 3} : Finset ℕ), (1 : ℝ)) = 16 := by
  rw [powerset_pair_prod {2, 3} (fun _ _ _ ↦ 1)]
  norm_num

-- With no primes there is just the pair of empty products.
example (A B : ℕ → Finset Bool) : truncatedMoment ∅ 1 {true} A B = 1 := by
  have h : shortSubsets ∅ 1 = {∅} := by decide
  simp [truncatedMoment, h]
