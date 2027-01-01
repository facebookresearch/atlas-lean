/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22DimensionQuotientCentralRefuted

/-!
# Consequences of noncentrality

A dimension subgroup can contain a noncentral element. Moreover, for some
`n > 2`, the subgroup `Dₙ` contains an element outside `γₙ₋₁`.
-/

namespace MathlibExtTest.GroupTheory
namespace DimensionSubgroupLowerCentralKourovka12Problem22DimensionQuotientCentralRefuted

open MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22Wanted

example : ∃ (G : Type) (_ : Group G) (n : ℕ) (x g : G),
    1 < n ∧ MemDimensionSubgroup n x ∧ x * g * x⁻¹ * g⁻¹ ≠ 1 := by
  by_contra h
  apply dimensionQuotientCentral_refuted
  intro G inst n hn x hx g
  by_cases he : n = 1
  · subst n
    simp
  by_cases hc : x * g * x⁻¹ * g⁻¹ = 1
  · rw [hc]
    exact Subgroup.one_mem _
  exact (h ⟨G, inst, n, x, g, by omega, hx, hc⟩).elim

example : ∃ (G : Type) (_ : Group G) (n : ℕ) (x : G),
    2 < n ∧ MemDimensionSubgroup n x ∧ x ∉ (⊤ : Subgroup G).lowerCentralSeries (n - 2) := by
  by_contra h
  apply dimensionQuotientCentral_refuted
  intro G inst n hn x hx g
  by_cases he : n = 1
  · subst n
    simp
  have hm : x ∈ (⊤ : Subgroup G).lowerCentralSeries (n - 2) := by
    by_cases h₂ : n = 2
    · subst n
      simp
    by_contra hmem
    exact h ⟨G, inst, n, x, by omega, hx, hmem⟩
  rw [show n - 1 = n - 2 + 1 by omega, Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mem_commutator hm (Subgroup.mem_top g)

end DimensionSubgroupLowerCentralKourovka12Problem22DimensionQuotientCentralRefuted
end MathlibExtTest.GroupTheory
