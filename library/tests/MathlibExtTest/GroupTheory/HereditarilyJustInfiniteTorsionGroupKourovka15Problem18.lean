/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Matrix.Reflection
import MathlibExt.GroupTheory.HereditarilyJustInfiniteTorsionGroupKourovka15Problem18

open MathlibExt.GroupTheory.HereditarilyJustInfiniteGroupsKourovka15Problem18Wanted

-- The group is an infinite, finitely generated and residually finite torsion group.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧ IsResiduallyFinite G ∧
    ∀ g : G, IsOfFinOrder g := by
  obtain ⟨G, _, hfg, ⟨hinf, hres, -⟩, htor⟩ := fgHereditarilyJustInfiniteTorsionGroup_holds
  exact ⟨G, inferInstance, hfg, hinf, hres, htor⟩

-- A hereditarily just infinite group is just infinite.
private theorem isJustInfinite {G : Type*} [Group G] (h : IsHereditarilyJustInfinite G) :
    IsJustInfinite G := by
  have := h.1
  refine ⟨h.1, fun N hN hne ↦ ?_⟩
  have h1 := (h.2.2 ⊤ inferInstance top_ne_bot).2 (N.subgroupOf ⊤) inferInstance fun h0 ↦
    hne (by rwa [Subgroup.subgroupOf_eq_bot, disjoint_top] at h0)
  exact ⟨by rw [← Subgroup.relIndex_top_right]; exact h1.index_ne_zero⟩

-- So every quotient of the group by a nontrivial normal subgroup is finite.
example : ∃ (G : Type) (_ : Group G), Infinite G ∧ (∀ g : G, IsOfFinOrder g) ∧
    ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → Finite (G ⧸ N) := by
  obtain ⟨G, _, -, h, htor⟩ := fgHereditarilyJustInfiniteTorsionGroup_holds
  refine ⟨G, inferInstance, h.1, htor, fun N hN hne ↦ ?_⟩
  have := (isJustInfinite h).2 N hN hne
  exact Subgroup.finite_quotient_of_finiteIndex

section elementary

variable {S : Type*} [Ring S]

-- The elementary matrix with entry `a` in the first row and the second column.
example (a : S) : (elem 0 1 (by decide) a).val = !![1, a, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elem, transvec, Matrix.vecMulVec_apply]

-- The elementary matrices with entry zero generate the trivial group.
example (m : ℕ) : elemGroup (fun _ ↦ (⊥ : AddSubgroup S)) m = ⊥ := by
  rw [elemGroup, Subgroup.closure_eq_bot_iff]
  rintro _ ⟨i, j, h, a, rfl : a = 0, rfl⟩
  refine Units.ext ?_
  simp [elem, transvec]

-- No filtration of a finite ring is separating.
example [Finite S] (I : ℕ → AddSubgroup S) : ¬ IsSeparating I := fun h ↦
  h.infinite (Set.toFinite _)

end elementary
