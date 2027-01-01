/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.Phylogenetics.LabelledRootedTree
import Mathlib.Tactic.FinCases

/-!
# Tests for rooted trees on labelled leaves

The tree on one label with a single vertex has clade `{0}` at that vertex, no nontrivial clade,
and Robinson–Foulds distance zero from itself. In the cherry on two labels, with root `0` and
leaves `1` and `2` carrying the labels `0` and `1`, the clade of the root is the set of both labels
and is a nontrivial clade, and the clade of the leaf `1` is `{0}`.
-/

namespace CSLibExtTest.Bioinformatics.Phylogenetics.LabelledRootedTree

open Cslib.Bioinformatics.Phylogenetics
open Cslib.Bioinformatics.Phylogenetics.LabelledRootedTree

/-- The tree on one label with a single vertex, both its root and its leaf. -/
private def single : LabelledRootedTree 1 Unit where
  graph := ⊥
  root := ()
  isRootedTree := Digraph.isRootedTree_iff.mpr ⟨
    fun _ h => h,
    fun v hv => (hv (Subsingleton.elim v ())).elim,
    fun v => by
      cases v
      exact Relation.ReflTransGen.refl⟩
  leaf := fun _ => ()
  leaf_injective := fun a b _ => Subsingleton.elim a b
  forall_not_adj_iff := fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ _ h => h⟩
  exists_two_children := fun _ ⟨_, h⟩ => h.elim

/-- The clade of the single vertex is the set of the only label. -/
theorem clade_single : single.clade () = {0} := by
  ext i
  rw [mem_clade]
  simp only [Finset.mem_singleton, Subsingleton.elim i 0, iff_true]
  exact Relation.ReflTransGen.refl

/-- The tree with a single vertex has no nontrivial clade. -/
theorem nontrivialClades_single : single.nontrivialClades = ∅ := by
  ext C
  rw [mem_nontrivialClades]
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, ⟨_, h⟩, _⟩
  exact h

/-- The Robinson–Foulds distance of the tree with a single vertex from itself is zero. -/
theorem rfDistance_single : rfDistance single single = 0 := by
  rw [rfDistance_eq]
  simp

/-- The edges of the cherry: from the root `0` to each other vertex. -/
private def cherryGraph : Digraph (Fin 3) := ⟨fun i j => i = 0 ∧ j ≠ 0⟩

/-- The cherry on two labels: root `0`, with leaves `1` and `2` carrying the labels `0` and
`1`. -/
private def cherry : LabelledRootedTree 2 (Fin 3) where
  graph := cherryGraph
  root := 0
  isRootedTree := Digraph.isRootedTree_iff.mpr ⟨
    fun _ h => h.2 rfl,
    fun j hj => ⟨0, ⟨rfl, hj⟩, fun _ h => h.1⟩,
    fun j => by
      by_cases h : j = 0
      · subst j
        exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨rfl, h⟩⟩
  leaf := Fin.succ
  leaf_injective := Fin.succ_injective 2
  forall_not_adj_iff := by
    intro v
    change (∀ w : Fin 3, ¬(v = 0 ∧ w ≠ 0)) ↔ v ∈ Set.range Fin.succ
    fin_cases v
    · simp only [Set.mem_range, Fin.zero_eta, true_and, not_not]
      constructor
      · intro h
        exact absurd (h 1) (by decide)
      · rintro ⟨i, hi⟩
        exact absurd hi (Fin.succ_ne_zero i)
    · simp only [Set.mem_range]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ _ h => absurd h.1 (by decide)⟩
    · simp only [Set.mem_range]
      exact ⟨fun _ => ⟨1, rfl⟩, fun _ _ h => absurd h.1 (by decide)⟩
  exists_two_children := by
    rintro v ⟨w, hv, -⟩
    exact ⟨1, 2, by decide, ⟨hv, by decide⟩, ⟨hv, by decide⟩⟩

/-- In the cherry, the clade of the root is the set of both labels. -/
theorem clade_cherry_root : cherry.clade 0 = Finset.univ := by
  ext i
  rw [mem_clade]
  simp only [Finset.mem_univ, iff_true]
  exact Relation.ReflTransGen.single ⟨rfl, Fin.succ_ne_zero i⟩

/-- In the cherry, the set of both labels is a nontrivial clade, the clade of the root. -/
theorem univ_mem_nontrivialClades_cherry : Finset.univ ∈ cherry.nontrivialClades := by
  rw [mem_nontrivialClades]
  exact ⟨0, ⟨1, rfl, by decide⟩, clade_cherry_root⟩

/-- In the cherry, the clade of the leaf `1` is the set of its label `0` alone. -/
theorem clade_cherry_leaf : cherry.clade 1 = {0} := by
  ext i
  rw [mem_clade, Finset.mem_singleton]
  constructor
  · intro h
    rcases h.cases_head with h | ⟨c, hc, -⟩
    · exact Fin.succ_injective 2 h.symm
    · exact absurd hc.1 (by decide)
  · rintro rfl
    exact Relation.ReflTransGen.refl

end CSLibExtTest.Bioinformatics.Phylogenetics.LabelledRootedTree
