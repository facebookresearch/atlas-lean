/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoGroupMinimalConditionCentralizersKourovka11Problem103
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for `2`-groups with the minimal condition on centralizers

The theorem with its definitions unfolded, commutative and finite groups, which satisfy the minimal
condition on centralizers, and an infinite power of a dihedral group, which does not.
-/

namespace MathlibExtTest.GroupTheory.TwoGroupMinimalConditionCentralizersKourovka11Problem103

open MathlibExt.GroupTheory.TwoGroupMinimalConditionCentralizersKourovka11Problem103Wanted

/-- The theorem with its definitions unfolded. -/
example (G : Type) [Group G] (h2 : ∀ g : G, ∃ k : ℕ, g ^ 2 ^ k = 1)
    (hG : ∀ X : ℕ → Set G, ∃ i, ¬ Subgroup.centralizer (X (i + 1)) < Subgroup.centralizer (X i))
    (s : Finset G) : Finite (Subgroup.closure (s : Set G)) :=
  twoGroupMinimalCentralizersLocallyFinite_holds G h2
    (fun ⟨X, hX⟩ ↦ (hG X).elim fun i hi ↦ hi (hX i)) s

/-- In a commutative group every centralizer is the whole group. -/
example (G : Type*) [CommGroup G] : MinimalConditionOnCentralizers G := by
  rintro ⟨X, hX⟩
  have h (s : Set G) : Subgroup.centralizer s = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.2 (by simp [CommGroup.center_eq_top])
  exact (hX 0).ne ((h _).trans (h _).symm)

/-- A finite group has finitely many subgroups. -/
example (G : Type*) [Group G] [Finite G] : MinimalConditionOnCentralizers G := fun ⟨X, hX⟩ ↦
  not_injective_infinite_finite (fun i ↦ Subgroup.centralizer (X i))
    (strictAnti_nat_of_succ_lt hX).injective

/-- The condition fails in the product of countably many dihedral groups of order `8`, which is a
`2`-group: the sequences that are trivial from position `i` on have smaller and smaller
centralizers. -/
example : IsPGroup 2 (ℕ → DihedralGroup 4) ∧
    ¬ MinimalConditionOnCentralizers (ℕ → DihedralGroup 4) := by
  have h4 : ∀ x : DihedralGroup 4, x ^ 2 ^ 2 = 1 := by decide
  have hne : (.sr 0 * .r 1 : DihedralGroup 4) ≠ .r 1 * .sr 0 := by decide
  refine ⟨fun g ↦ ⟨2, funext fun j ↦ h4 (g j)⟩, fun h ↦ h ⟨fun i ↦ {f | ∀ j ≥ i, f j = 1}, fun i ↦
    lt_of_le_not_ge (Subgroup.centralizer_le fun f hf j hj ↦ hf j (by lia)) fun hle ↦ ?_⟩⟩
  have hmem : Pi.mulSingle i (.r 1) ∈
      Subgroup.centralizer {f : ℕ → DihedralGroup 4 | ∀ j ≥ i, f j = 1} := by
    refine Subgroup.mem_centralizer_iff.2 fun f hf ↦ funext fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [hf j le_rfl]
    · simp [Pi.mulSingle_eq_of_ne hj]
  have hcomm := congrFun (Subgroup.mem_centralizer_iff.1 (hle hmem) (Pi.mulSingle i (.sr 0))
    fun j hj ↦ Pi.mulSingle_eq_of_ne (by lia) _) i
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same] at hcomm
  exact hne hcomm

end MathlibExtTest.GroupTheory.TwoGroupMinimalConditionCentralizersKourovka11Problem103
