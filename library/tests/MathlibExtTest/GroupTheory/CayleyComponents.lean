/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CayleyComponents
import MathlibExt.GroupTheory.CayleyTreeFreeBasis

/-!
# Tests of components and diameter

With no generators, a nontrivial finite group has one component per element and infinite extended
diameter. On the trivial group the empty set generates, and radius zero suffices. On a nontrivial
finite group all nonidentity elements together give radius one.
-/

open scoped Pointwise
open SimpleGraph MetaMathlibExt
open MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33 (RegularCayleyGraph)

example (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    Nat.card (mulCayley (∅ : Set G)).ConnectedComponent = Nat.card G ∧
      (mulCayley (∅ : Set G)).ediam = ⊤ := by
  have h := cayley_connectedComponents (∅ : Set G) (by simp) (by simp)
  rw [fromRel_directedCayleyGraph_adj_eq_mulCayley] at h
  exact ⟨by simpa using h.2.2.1, (h.2.2.2.2.2 (by simp)).2⟩

example : IsLeast {m : ℕ | (⋃ j ≤ m, (∅ : Set Unit) ^ j) = Set.univ} 0 := by
  let C : RegularCayleyGraph Unit 0 :=
    ⟨∅, by simp, by simp, fun g => ⟨[], by simp, Subsingleton.elim _ _⟩, rfl⟩
  have h := (mulCayley_diameter C).2.2.2
  simpa [C, diam, ediam_eq_zero_of_subsingleton] using h

example (G : Type*) [Group G] [Fintype G] [DecidableEq G] [Nontrivial G] :
    (mulCayley ({1}ᶜ : Set G)).diam = 1 := by
  let S := Finset.univ.erase (1 : G)
  have hS : (S : Set G) = {1}ᶜ := by ext; simp [S]
  let C : RegularCayleyGraph G S.card :=
    ⟨S, by simp [S], by simp [S], fun g => by
      by_cases h : g = 1
      · exact ⟨[], by simp, h.symm⟩
      · exact ⟨[g], by simp [S, h], by simp⟩, rfl⟩
  have h := (mulCayley_diameter C).2.2.2
  rw [← hS]
  refine le_antisymm (h.2 (show (1 : ℕ) ∈ _ from ?_)) ?_
  · refine Set.eq_univ_of_forall fun g => ?_
    by_cases hg : g = 1
    · exact Set.mem_iUnion₂.mpr ⟨0, by decide, by simp [hg]⟩
    · exact Set.mem_iUnion₂.mpr ⟨1, le_rfl, by simpa [C, hS]⟩
  · exact Nat.pos_of_ne_zero (diam_ne_zero_of_ediam_ne_top
      (connected_iff_ediam_ne_top.mp (mulCayley_diameter C).1))
