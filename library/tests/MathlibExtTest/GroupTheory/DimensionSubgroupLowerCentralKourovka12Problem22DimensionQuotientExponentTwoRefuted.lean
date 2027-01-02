/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22DimensionQuotientExponentTwoRefuted

/-!
# Tests for the dimension quotient exponent question
-/

namespace MathlibExtTest.GroupTheory
namespace DimensionSubgroupLowerCentralKourovka12Problem22DimensionQuotientExponentTwoRefuted

open MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22Wanted

-- A counterexample must occur beyond the first term and have nontrivial square.
example : ∃ (G : Type) (_ : Group G) (n : ℕ) (x : G), 1 < n ∧ MemDimensionSubgroup n x ∧
    x ^ 2 ≠ 1 ∧ x ^ 2 ∉ (⊤ : Subgroup G).lowerCentralSeries (n - 1) := by
  by_contra h
  apply dimensionQuotientExponentTwo_refuted
  intro G inst n hn x hx
  by_cases h1 : n = 1
  · subst n
    simp
  by_cases hs : x ^ 2 = 1
  · rw [hs]
    exact Subgroup.one_mem _
  exact Classical.byContradiction fun he => h ⟨G, inst, n, x, by omega, hx, hs, he⟩

end DimensionSubgroupLowerCentralKourovka12Problem22DimensionQuotientExponentTwoRefuted
end MathlibExtTest.GroupTheory
