/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ApproximateSubgroupNilpotentQuotient

/-!
# Tests for the nilpotent quotients of finite approximate subgroups

The theorem is applied to finite subgroups, which are `1`-approximate subgroups, and to finite
approximate subgroups whose fourth power contains no nontrivial subgroup.
-/

namespace MathlibExtTest.GroupTheory.ApproximateSubgroupNilpotentQuotient

open MetaMathlibExt
open scoped Pointwise

/-- One constant serves all finite subgroups of all groups, and the normal subgroup lies in the
given finite subgroup. -/
example : ∃ C : ℕ, ∀ {G : Type*} [Group G] (P : Subgroup G), (P : Set G).Finite →
    ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal),
      Subgroup.upperCentralSeries (H ⧸ N) C = ⊤ ∧ ((↑) '' (N : Set H) : Set G) ⊆ P := by
  obtain ⟨C, hC⟩ := exists_nilpotent_quotient_of_isApproximateSubgroup 1
  refine ⟨C, fun {G} _ P hP => ?_⟩
  obtain ⟨H, N, hN, -, -, h1, -, -, h4, -, -⟩ := hC hP IsApproximateSubgroup.subgroup
  exact ⟨H, N, hN, h1, h4.trans (by simp)⟩

/-- If the fourth power of a finite approximate subgroup contains no nontrivial subgroup, then it is
covered by boundedly many left translates of a nilpotent subgroup of bounded class. -/
example (K : ℝ) : ∃ C : ℕ, ∀ {G : Type*} [Group G] {A : Set G}, A.Finite →
    IsApproximateSubgroup K A → (∀ P : Subgroup G, (P : Set G) ⊆ A ^ 4 → P = ⊥) →
      ∃ (H : Subgroup G) (F : Finset G), Subgroup.upperCentralSeries H C = ⊤ ∧ F.card ≤ C ∧
        A ^ 4 ⊆ (F : Set G) * (H : Set G) := by
  obtain ⟨C, hC⟩ := exists_nilpotent_quotient_of_isApproximateSubgroup K
  refine ⟨C, fun {G} _ {A} hfin hA hsub => ?_⟩
  obtain ⟨H, N, hN, -, F, h1, -, -, h4, h5, h6⟩ := hC hfin hA
  obtain rfl : N = ⊥ := (Subgroup.map_eq_bot_iff_of_injective N H.subtype_injective).1
    (hsub (N.map H.subtype) (by simpa using h4))
  have hnil : Group.IsNilpotent (H ⧸ (⊥ : Subgroup H)) := ⟨C, h1⟩
  have hs : Function.Surjective (QuotientGroup.quotientBot (G := H)).toMonoidHom :=
    (QuotientGroup.quotientBot (G := H)).surjective
  have hH : Group.IsNilpotent H := Group.nilpotent_of_surjective _ hs
  exact ⟨H, F, Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.2
    ((Group.nilpotencyClass_le_of_surjective _ hs).trans
      (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 h1)), h5, h6⟩

end MathlibExtTest.GroupTheory.ApproximateSubgroupNilpotentQuotient
