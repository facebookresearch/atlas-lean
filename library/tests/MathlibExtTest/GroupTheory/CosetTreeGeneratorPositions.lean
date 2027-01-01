/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CosetTreeGeneratorPositions
import Mathlib.Algebra.Group.Fin.Basic

open Subgroup.RightTransversal Representation.InducedCharacter

-- At index one the root needs no defining edge; every generator position survives.
example {G : Type*} [Group G] {m : ℕ} (s : Fin m → G) (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ tree : Set (RightCosets (⊤ : Subgroup G) × Fin m),
      tree = ∅ ∧ (Set.univ \ tree).ncard = m := by
  obtain ⟨_, tree, _, _, _, _, _, _, _, _, ht, hc⟩ :=
    exists_cosetDiscoveryTree_ncard G ⊤ m 1 s hs Subgroup.index_top
  have finCosets : Finite (RightCosets (⊤ : Subgroup G)) :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).finite_iff.mpr inferInstance
  exact ⟨tree, (Set.ncard_eq_zero (s := tree)).mp ht, by simpa using hc⟩

-- In the group of order two, use the same generator at both indices. Only one of the
-- two parallel edges can discover its target; the other survives among the three positions.
example :
    let G := Multiplicative (Fin 2)
    let Q := RightCosets (⊥ : Subgroup G)
    ∃ tree : Set (Q × Fin 2), (Set.univ \ tree).ncard = 3 ∧
      ∃ q i, (q, i) ∈ tree ∧ (q, i + 1) ∉ tree := by
  intro G Q
  let a : G := Multiplicative.ofAdd 1
  let s : Fin 2 → G := fun _ ↦ a
  have hs : Subgroup.closure (Set.range s) = ⊤ := by
    apply top_unique
    intro x _
    have dichotomy : ∀ y : G, y = 1 ∨ y = a := by decide
    obtain rfl | rfl := dichotomy x
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨0, rfl⟩
  have hindex : (⊥ : Subgroup G).index = 2 := by
    rw [Subgroup.index_bot]
    exact Nat.card_fin 2
  obtain ⟨_, tree, _, _, bij, _, _, _, _, _, ht, hc⟩ :=
    exists_cosetDiscoveryTree_ncard G ⊥ 2 2 s hs hindex
  have hn : tree.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at ht
  obtain ⟨⟨q, i⟩, hi⟩ := hn
  refine ⟨tree, hc, q, i, hi, fun hj ↦ ?_⟩
  have he : (q, i) = (q, i + 1) := bij.injOn hi hj rfl
  exact (show ∀ j : Fin 2, j ≠ j + 1 by decide) i (congrArg Prod.snd he)
