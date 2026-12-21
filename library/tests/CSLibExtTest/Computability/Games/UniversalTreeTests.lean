/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.UniversalTree

/-!
# Tests for universal trees

* The complete tree with `3` children per internal node and height `2` has `9` leaves, computed
  from the definitions and from the theorem.
* The tree with a single child carrying two leaves has height `2` and size `2`, so it embeds into
  `completeTree 2 2`. It does not embed into `completeTree 1 2`, since an inner node with two
  children has no strictly monotone map into the one child of `completeTree 1 1`; so that complete
  tree is not `(2, 2)`-universal.
* A tree with fewer leaves than `n` embeds as well (`embeds_completeTree_of_size_le`).
* Without `0 < n`, `completeTree 0 1 = .node []` has no height `1`.
-/

@[expose] public section

namespace CSLibExtTest.Computability.Games.UniversalTreeTests

open Cslib.UniversalTreeWanted

/-- The tree with a single child carrying two leaves. -/
abbrev forkTree : Tree := .node [.node [.leaf, .leaf]]

/-- The tree with a single child carrying one leaf. -/
abbrev pathTree : Tree := .node [.node [.leaf]]

theorem forkTree_hasHeight : HasHeight forkTree 2 :=
  .node (by simp) fun t ht => by
    simp only [List.mem_singleton] at ht
    subst ht
    exact .node (by simp) fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> exact .leaf

theorem forkTree_size : forkTree.size = 2 := by
  simp [Tree.size]

/-- The size of a complete tree, from the definitions. -/
example : (completeTree 3 2).size = 9 := by
  simp [completeTree, Tree.size]

/-- The size of a complete tree, from the theorem. -/
example : (completeTree 3 2).size = 9 :=
  (complete_tree_universal (n := 3) (h := 2) (by decide)).2.2

/-- A tree of size `2` and height `2` embeds into `completeTree 2 2`, by the theorem. -/
example : Embeds forkTree (completeTree 2 2) :=
  (complete_tree_universal (n := 2) (h := 2) (by decide)).2.1 forkTree forkTree_hasHeight
    forkTree_size

/-- A tree of size `1` and height `2` embeds into `completeTree 2 2` too. -/
example : Embeds pathTree (completeTree 2 2) :=
  embeds_completeTree_of_size_le
    (.node (by simp) fun t ht => by
      simp only [List.mem_singleton] at ht
      subst ht
      exact .node (by simp) fun u hu => by
        simp only [List.mem_singleton] at hu
        subst hu
        exact .leaf)
    (by simp [Tree.size])

/-- The fork tree does not embed into `completeTree 1 2 = .node [.node [.leaf]]`. -/
theorem not_embeds_forkTree : ¬ Embeds forkTree (completeTree 1 2) := by
  intro he
  simp only [completeTree, List.replicate_one] at he
  cases he with
  | node f _ hf =>
    have h0 := hf ⟨0, by simp⟩
    simp only [Fin.getElem_fin] at h0
    have hidx : (f ⟨0, by simp⟩).val = 0 := by
      have := (f ⟨0, by simp⟩).isLt
      simp only [List.length_singleton] at this
      omega
    simp only [hidx, List.getElem_cons_zero] at h0
    cases h0 with
    | node g hg _ =>
      have hlt := hg ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp [Fin.lt_def])
      have h1 := (g ⟨1, by simp⟩).isLt
      simp only [List.length_singleton] at h1
      rw [Fin.lt_def] at hlt
      omega

/-- So `completeTree 1 2` is not `(2, 2)`-universal: the theorem's `n` cannot be lowered. -/
example : ¬ IsUniversal 2 2 (completeTree 1 2) := fun hu =>
  not_embeds_forkTree (hu forkTree forkTree_hasHeight forkTree_size)

/-- Without `0 < n`, the complete tree `completeTree 0 1 = .node []` has no height `1`. -/
example : ¬ HasHeight (completeTree 0 1) 1 := by
  intro hh
  simp only [completeTree, List.replicate_zero] at hh
  cases hh with
  | node hne _ => exact hne rfl

#print axioms complete_tree_universal

end CSLibExtTest.Computability.Games.UniversalTreeTests
