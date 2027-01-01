/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesAtLeastCoprimePairsInclusionExclusion

/-!
# Tests for inclusion–exclusion with at least `r` coprime pairs

The triple `(2, 3, 4)` has exactly two coprime pairs, `(2, 3)` and `(3, 4)`, so the alternating
sum is `1` for `r = 2` and `0` for `r = 3`. The triple `(6, 10, 15)` has no coprime pair, so the
sum is `0` already for `r = 1`.
-/

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.TothAtLeastCoprimePairs

open Finset MetaMathlibExt

/-- For `(2, 3, 4)`, which has two coprime pairs, the sum for `r = 2` is `1`. -/
example :
    ∑ j ∈ Icc 2 (3 * (3 - 1) / 2), (-1 : ℤ) ^ (j - 2) * ((j - 1).choose (2 - 1) : ℤ) *
        ∑ E ∈ (univ.filter fun e : Fin 3 × Fin 3 => e.1 < e.2).powersetCard j,
          (coprimalityIndicator E ![2, 3, 4] : ℤ) = 1 := by
  rw [← at_least_coprime_pairs_inclusion_exclusion (by decide) 2 (by decide),
    coprimePairCount_small_values.1]
  rfl

/-- For `(2, 3, 4)`, the sum for `r = 3` is `0`: the triple does not have three coprime pairs. -/
example :
    ∑ j ∈ Icc 3 (3 * (3 - 1) / 2), (-1 : ℤ) ^ (j - 3) * ((j - 1).choose (3 - 1) : ℤ) *
        ∑ E ∈ (univ.filter fun e : Fin 3 × Fin 3 => e.1 < e.2).powersetCard j,
          (coprimalityIndicator E ![2, 3, 4] : ℤ) = 0 := by
  rw [← at_least_coprime_pairs_inclusion_exclusion (by decide) 3 (by decide),
    coprimePairCount_small_values.1]
  rfl

/-- The pairwise non-coprime triple `(6, 10, 15)` has no coprime pair, so the sum for `r = 1` is
`0`. -/
example :
    ∑ j ∈ Icc 1 (3 * (3 - 1) / 2), (-1 : ℤ) ^ (j - 1) * ((j - 1).choose (1 - 1) : ℤ) *
        ∑ E ∈ (univ.filter fun e : Fin 3 × Fin 3 => e.1 < e.2).powersetCard j,
          (coprimalityIndicator E ![6, 10, 15] : ℤ) = 0 := by
  rw [← at_least_coprime_pairs_inclusion_exclusion (by decide) 1 (by decide),
    coprimePairCount_small_values.2]
  rfl

/-- The general identity also covers tuples with one component, which have no pairs: for every
`n : Fin 1 → ℕ` the indicator of at least one coprime pair is `0`. -/
example (n : Fin 1 → ℕ) : (if 1 ≤ coprimePairCount n then 1 else 0 : ℤ) = 0 := by
  rw [at_least_coprime_pairs_inclusion_exclusion_general 1 le_rfl n]
  simp

end MathlibExtTest.NumberTheory.ArithmeticFunction.TothAtLeastCoprimePairs
