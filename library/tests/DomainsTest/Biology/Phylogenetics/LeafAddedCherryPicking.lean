/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.Phylogenetics.Splits
import Domains.Biology.Phylogenetics.LeafAddedCherryPicking

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open Domains.Biology.Phylogenetics.LeafAddedCherryPicking
open WantedExt.Biology.TreeChildHybridizationWanted
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

namespace DomainsTest.Biology.Phylogenetics.LeafAddedCherryPickingTest

/-! ### Unfolding the network definitions

`Domains.Biology.Phylogenetics.TreeChildHybridizationDefs` exposes the bodies of its definitions;
these local lemmas name the unfoldings that the examples below use. -/

private theorem arc_iff {N : Network} {u v : ℕ} : Arc N u v ↔ (u, v) ∈ N.arcs := Iff.rfl

private theorem indegree_def (N : Network) (v : ℕ) :
    indegree N v = (N.arcs.filter fun e => e.2 == v).length := rfl

private theorem outdegree_def (N : Network) (v : ℕ) :
    outdegree N v = (N.arcs.filter fun e => e.1 == v).length := rfl

private theorem isNetwork_iff {n : ℕ} {N : Network} :
    IsNetwork n N ↔
      N.root < N.vertices ∧ N.arcs.Nodup ∧ N.labels.Nodup ∧ N.labels.length = n ∧
      (∀ v ∈ N.labels, v < N.vertices) ∧
      (∀ e ∈ N.arcs, e.1 < N.vertices ∧ e.2 < N.vertices) ∧
      (∀ v < N.vertices, ¬ Relation.TransGen (Arc N) v v) ∧
      (∀ v < N.vertices, Relation.ReflTransGen (Arc N) N.root v) ∧
      (if n = 1 then N.vertices = 1 ∧ N.arcs = [] ∧ N.labels = [N.root]
       else N.root ∉ N.labels ∧ ∀ v < N.vertices,
         if v = N.root then indegree N v = 0 ∧ outdegree N v = 2
         else if v ∈ N.labels then indegree N v = 1 ∧ outdegree N v = 0
         else (indegree N v = 1 ∧ outdegree N v = 2) ∨
           (2 ≤ indegree N v ∧ outdegree N v = 1)) := Iff.rfl

private theorem treeChild_iff {N : Network} :
    TreeChild N ↔ ∀ v < N.vertices, outdegree N v ≠ 0 → ∃ w, Arc N v w ∧ indegree N w = 1 :=
  Iff.rfl

private theorem hybridization_def (N : Network) :
    hybridization N = ((List.range N.vertices).map fun v => indegree N v - 1).sum := rfl

private theorem pathArcs_def (p : List ℕ) : pathArcs p = (p.zip p.tail).toFinset := rfl

private theorem directedPath_iff {N : Network} {u v : ℕ} {p : List ℕ} :
    DirectedPath N u v p ↔
      p.head? = some u ∧ p.getLast? = some v ∧ 2 ≤ p.length ∧ p.Nodup ∧ p.IsChain (Arc N) :=
  Iff.rfl

private theorem displays_iff {N : Network} {T : PlaneTree ℕ} :
    Displays N T ↔ ∃ v E, Embeds N T v E := Iff.rfl

private theorem weight_def (n : ℕ) (S : Sequence) :
    weight n S = (S.pairs.length : ℤ) + 1 - n := rfl

/-! ### Trees on the leaves `0, 1, 2`, by their clusters -/

/-- The binary tree that groups `0` with `1`. -/
private def groups01 : Finset (Finset ℕ) := {{0, 1, 2}, {0, 1}, {0}, {1}, {2}}

/-- The binary tree that groups `1` with `2`. -/
private def groups12 : Finset (Finset ℕ) := {{0, 1, 2}, {1, 2}, {0}, {1}, {2}}

/-- The star tree: the three leaves hang from the root. -/
private def star : Finset (Finset ℕ) := {{0, 1, 2}, {0}, {1}, {2}}

example : IsHierarchy (Finset.range 3) groups01 := by unfold IsHierarchy; decide
example : IsHierarchy (Finset.range 3) groups12 := by unfold IsHierarchy; decide
example : IsHierarchy (Finset.range 3) star := by unfold IsHierarchy; decide

/-! ### Cherries and cherry picking -/

example : IsCherry groups01 0 1 := by decide
example : ¬ IsCherry groups01 0 2 := by decide
-- A leaf is never in a cherry with itself, and a pair needs two leaves of the tree.
example : ¬ IsCherry groups01 0 0 := by decide
example : ¬ IsCherry groups01 0 5 := by decide
-- In a non-binary tree, any two leaves with the same parent form a cherry.
example : IsCherry star 0 2 := by decide

-- Picking `(0, 1)` deletes `0` and suppresses its parent.
example : pickCherry 0 1 groups01 = {{1, 2}, {1}, {2}} := by rw [pickCherry_def]; decide
-- A pair that is not a cherry leaves the tree unchanged.
example : pickCherry 0 2 groups01 = groups01 := by rw [pickCherry_def]; decide
-- A parent left with two children is kept.
example : pickCherry 0 1 ({{0, 1, 2, 3}, {0, 1, 2}, {0}, {1}, {2}, {3}} : Finset (Finset ℕ)) =
    {{1, 2, 3}, {1, 2}, {1}, {2}, {3}} := by rw [pickCherry_def]; decide
-- A root left with one child is deleted: a two-leaf tree becomes a single vertex.
example : pickCherry 0 1 ({{0, 1}, {0}, {1}} : Finset (Finset ℕ)) = {{1}} := by
  rw [pickCherry_def]; decide

/-! ### Cherry-picking sequences -/

-- `(0, 1), (2, 1), (0, 1), (1, -)` reduces both binary trees to the vertex `1`.
example : IsCherryPickingSequence (Finset.range 3) {groups01, groups12}
    [(0, 1), (2, 1), (0, 1)] 1 := by
  rw [isCherryPickingSequence_iff]; simp only [pickCherry_def]; decide

-- This sequence reduces both trees to the vertex `0`, but the leaf `1` picked first is the
-- second entry of the next pair, against the condition on the pairs.
example : [(1, 0), (2, 1), (1, 0), (2, 0)].foldl (fun U p => pickCherry p.1 p.2 U) groups01 =
    {{0}} := by simp only [pickCherry_def]; decide
example : [(1, 0), (2, 1), (1, 0), (2, 0)].foldl (fun U p => pickCherry p.1 p.2 U) groups12 =
    {{0}} := by simp only [pickCherry_def]; decide
example : ¬ IsCherryPickingSequence (Finset.range 3) {groups01, groups12}
    [(1, 0), (2, 1), (1, 0), (2, 0)] 0 := by
  rw [isCherryPickingSequence_iff]; simp only [pickCherry_def]; decide

-- The entries must lie in the given leaf set.
example : ¬ IsCherryPickingSequence (Finset.range 2) {groups01, groups12}
    [(0, 1), (2, 1), (0, 1)] 1 := by
  rw [isCherryPickingSequence_iff]; simp only [pickCherry_def]; decide

/-! ### Attaching leaves -/

/-- `groups01` with the new leaf `3` on the edge into the leaf `0`. -/
private def above0 : Finset (Finset ℕ) :=
  {{0, 1, 2, 3}, {0, 1, 3}, {0, 3}, {0}, {1}, {2}, {3}}

/-- `groups01` with a new root whose children are the old root and the new leaf `3`. -/
private def aboveRoot : Finset (Finset ℕ) :=
  {{0, 1, 2, 3}, {0, 1, 2}, {0, 1}, {0}, {1}, {2}, {3}}

/-- `star` with the new leaf `3` joined to its root. -/
private def star4 : Finset (Finset ℕ) := {{0, 1, 2, 3}, {0}, {1}, {2}, {3}}

example : AttachesLeaf groups01 above0 3 := by rw [attachesLeaf_iff]; decide
example : AttachesLeaf groups01 aboveRoot 3 := by rw [attachesLeaf_iff]; decide
example : AttachesLeaf star star4 3 := by rw [attachesLeaf_iff]; decide
example : IsHierarchy (Finset.range 4) above0 := by unfold IsHierarchy; decide
example : IsHierarchy (Finset.range 4) star4 := by unfold IsHierarchy; decide

-- A leaf is not an interior vertex: hanging `3` below the leaf `0` is not an attachment.
example : ¬ AttachesLeaf groups01 {{0, 1, 2, 3}, {0, 1, 3}, {0, 3}, {1}, {2}, {3}} 3 := by
  rw [attachesLeaf_iff]; decide
-- The new leaf must be new.
example : ¬ AttachesLeaf groups01 groups01 2 := by rw [attachesLeaf_iff]; decide

-- Attaching `3` and then `4`, each above the current root.
example : AttachesLeaves groups01 {3, 4}
    {{0, 1, 2, 3, 4}, {0, 1, 2, 3}, {0, 1, 2}, {0, 1}, {0}, {1}, {2}, {3}, {4}} :=
  .cons (U := aboveRoot) (by decide) (by rw [attachesLeaf_iff]; decide)
    (.cons (U := {{0, 1, 2, 3, 4}, {0, 1, 2, 3}, {0, 1, 2}, {0, 1}, {0}, {1}, {2}, {3}, {4}})
      (by decide) (by rw [attachesLeaf_iff]; decide) (.nil _))

-- `(0, 1), (1, 2), (2, 3), (3, -)` picks the tree `groups01` with the auxiliary leaf `3` above
-- its root.
example : IsLeafAddedCherryPickingSequence (Finset.range 3) {groups01} {3}
    [(0, 1), (1, 2), (2, 3)] 3 := by
  rw [isLeafAddedCherryPickingSequence_iff]
  refine ⟨by decide, {aboveRoot}, attachesLeavesToAll_iff.mpr ⟨fun _ => aboveRoot, ?_, by decide⟩,
    by rw [isCherryPickingSequence_iff]; simp only [pickCherry_def]; decide⟩
  intro T hT
  rw [Finset.mem_singleton.mp hT]
  exact .cons (U := aboveRoot) (Finset.notMem_empty 3) (by rw [attachesLeaf_iff]; decide) (.nil _)

/-! ### Binary refinements -/

/-- A drawing of the binary tree that groups `0` with `1`. -/
private def drawing01 : PlaneTree.On (Finset.range 3) :=
  ⟨.node (.node (.leaf 0) (.leaf 1)) (.leaf 2), by decide⟩

example : IsBinaryRefinement drawing01 groups01 := by rw [isBinaryRefinement_iff]; decide
-- A binary tree refines the star tree on its leaves.
example : IsBinaryRefinement drawing01 star := by rw [isBinaryRefinement_iff]; decide
example : ¬ IsBinaryRefinement drawing01 groups12 := by rw [isBinaryRefinement_iff]; decide

/-- A caterpillar drawing on the leaves `0, 1, 2, 3`. -/
private def caterpillar : PlaneTree.On (Finset.range 4) :=
  ⟨.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3), by decide⟩

-- Contracting the edge into the vertex with cluster `{0, 1, 2}` gives a tree whose cluster
-- `{0, 1}` sits at depth two in the caterpillar.
example : IsBinaryRefinement caterpillar {{0, 1, 2, 3}, {0, 1}, {0}, {1}, {2}, {3}} := by
  rw [isBinaryRefinement_iff]; decide
-- `{1, 2, 3}` is the leaf set of no subtree of the caterpillar.
example : ¬ IsBinaryRefinement caterpillar {{0, 1, 2, 3}, {1, 2, 3}, {0}, {1}, {2}, {3}} := by
  rw [isBinaryRefinement_iff]; decide

/-! ### Networks and the display of trees -/

/-- The network with root `0` and leaf children `1` and `2`, which carry the taxa `0` and `1`. -/
private def cherryNet : Network := ⟨3, 0, [(0, 1), (0, 2)], [1, 2]⟩

private theorem cherryNet_arc_lt {u w : ℕ} (h : Arc cherryNet u w) : u < w := by
  simp [arc_iff, cherryNet] at h
  omega

/-- `cherryNet` is a phylogenetic network on the taxa `0, 1`. -/
private theorem cherryNet_isNetwork : IsNetwork 2 cherryNet := by
  rw [isNetwork_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_,
    by simp only [indegree_def, outdegree_def]; decide⟩
  · intro v _ h
    have key : ∀ {a b : ℕ}, Relation.TransGen (Arc cherryNet) a b → a < b := by
      intro a b hab
      induction hab with
      | single h => exact cherryNet_arc_lt h
      | tail _ h ih => exact lt_trans ih (cherryNet_arc_lt h)
    exact lt_irrefl v (key h)
  · intro v hv
    have : v = 0 ∨ v = 1 ∨ v = 2 := by simp only [cherryNet] at hv; omega
    rcases this with rfl | rfl | rfl
    · exact .refl
    · exact .single (by simp [arc_iff, cherryNet])
    · exact .single (by simp [arc_iff, cherryNet])

/-- `cherryNet` is tree-child. -/
private theorem cherryNet_treeChild : TreeChild cherryNet := by
  rw [treeChild_iff]
  intro v hv hout
  have : v = 0 ∨ v = 1 ∨ v = 2 := by simp only [cherryNet] at hv; omega
  rcases this with rfl | rfl | rfl
  · exact ⟨1, by simp [arc_iff, cherryNet], by rw [indegree_def]; decide⟩
  · exact absurd (by rw [outdegree_def]; decide : outdegree cherryNet 1 = 0) hout
  · exact absurd (by rw [outdegree_def]; decide : outdegree cherryNet 2 = 0) hout

/-- `cherryNet` has hybridisation number `0`. -/
private theorem cherryNet_hybridization : hybridization cherryNet = 0 := by
  simp only [hybridization_def, indegree_def]; decide

/-- The two-leaf tree, by its clusters. -/
private def twoLeaves : Finset (Finset ℕ) := {{0, 1}, {0}, {1}}

/-- `cherryNet` displays the two-leaf tree on the taxa `0, 1`. -/
private theorem cherryNet_displays : DisplaysTree cherryNet (Finset.range 2) twoLeaves :=
  displaysTree_iff.mpr ⟨⟨.node (.leaf 0) (.leaf 1), by decide⟩,
    isBinaryRefinement_iff.mpr (by decide), displays_iff.mpr ⟨0, _,
      .node _ _ 0 1 2 [0, 1] [0, 2] _ _ (.leaf 0 1 rfl) (.leaf 1 2 rfl)
        (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, cherryNet]⟩)
        (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, cherryNet]⟩)
        (by simp only [pathArcs_def]; decide)⟩⟩

/-- The network with root `0`, tree vertices `1` and `2`, a reticulation `4` with parents `1` and
`2`, and leaves `3`, `5`, `6`, which carry the taxa `0`, `1`, `2`. -/
private def retNet : Network :=
  ⟨7, 0, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 6), (4, 5)], [3, 5, 6]⟩

private theorem retNet_arc_lt {u w : ℕ} (h : Arc retNet u w) : u < w := by
  simp [arc_iff, retNet] at h
  omega

/-- `retNet` is a phylogenetic network on the taxa `0, 1, 2`. -/
private theorem retNet_isNetwork : IsNetwork 3 retNet := by
  rw [isNetwork_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_,
    by simp only [indegree_def, outdegree_def]; decide⟩
  · intro v _ h
    have key : ∀ {a b : ℕ}, Relation.TransGen (Arc retNet) a b → a < b := by
      intro a b hab
      induction hab with
      | single h => exact retNet_arc_lt h
      | tail _ h ih => exact lt_trans ih (retNet_arc_lt h)
    exact lt_irrefl v (key h)
  · intro v hv
    have h01 : Relation.ReflTransGen (Arc retNet) 0 1 := .single (by simp [arc_iff, retNet])
    have h02 : Relation.ReflTransGen (Arc retNet) 0 2 := .single (by simp [arc_iff, retNet])
    have h04 : Relation.ReflTransGen (Arc retNet) 0 4 := h01.tail (by simp [arc_iff, retNet])
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
      simp only [retNet] at hv; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact h01
    · exact h02
    · exact h01.tail (by simp [arc_iff, retNet])
    · exact h04
    · exact h04.tail (by simp [arc_iff, retNet])
    · exact h02.tail (by simp [arc_iff, retNet])

/-- `retNet` is tree-child. -/
private theorem retNet_treeChild : TreeChild retNet := by
  rw [treeChild_iff]
  intro v hv hout
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
    simp only [retNet] at hv; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [arc_iff, retNet], by rw [indegree_def]; decide⟩
  · exact ⟨3, by simp [arc_iff, retNet], by rw [indegree_def]; decide⟩
  · exact ⟨6, by simp [arc_iff, retNet], by rw [indegree_def]; decide⟩
  · exact absurd (by rw [outdegree_def]; decide : outdegree retNet 3 = 0) hout
  · exact ⟨5, by simp [arc_iff, retNet], by rw [indegree_def]; decide⟩
  · exact absurd (by rw [outdegree_def]; decide : outdegree retNet 5 = 0) hout
  · exact absurd (by rw [outdegree_def]; decide : outdegree retNet 6 = 0) hout

/-- `retNet` has hybridisation number `1`. -/
private theorem retNet_hybridization : hybridization retNet = 1 := by
  simp only [hybridization_def, indegree_def]; decide

/-- `retNet` displays the tree on the taxa `0, 1, 2` that groups `0` with `1`. -/
private theorem retNet_displays01 : DisplaysTree retNet (Finset.range 3) groups01 :=
  displaysTree_iff.mpr ⟨⟨.node (.node (.leaf 0) (.leaf 1)) (.leaf 2), by decide⟩,
    isBinaryRefinement_iff.mpr (by decide), displays_iff.mpr ⟨0, _,
      .node _ _ 0 1 6 [0, 1] [0, 2, 6] _ _
        (.node _ _ 1 3 5 [1, 3] [1, 4, 5] _ _ (.leaf 0 3 rfl) (.leaf 1 5 rfl)
          (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, retNet]⟩)
          (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, retNet]⟩)
          (by simp only [pathArcs_def]; decide))
        (.leaf 2 6 rfl)
        (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, retNet]⟩)
        (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, retNet]⟩)
        (by simp only [pathArcs_def]; decide)⟩⟩

/-- `retNet` displays the tree on the taxa `0, 1, 2` that groups `1` with `2`. -/
private theorem retNet_displays12 : DisplaysTree retNet (Finset.range 3) groups12 :=
  displaysTree_iff.mpr ⟨⟨.node (.node (.leaf 1) (.leaf 2)) (.leaf 0), by decide⟩,
    isBinaryRefinement_iff.mpr (by decide), displays_iff.mpr ⟨0, _,
      .node _ _ 0 2 3 [0, 2] [0, 1, 3] _ _
        (.node _ _ 2 5 6 [2, 4, 5] [2, 6] _ _ (.leaf 1 5 rfl) (.leaf 2 6 rfl)
          (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, retNet]⟩)
          (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, retNet]⟩)
          (by simp only [pathArcs_def]; decide))
        (.leaf 0 3 rfl)
        (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, retNet]⟩)
        (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, retNet]⟩)
        (by simp only [pathArcs_def]; decide)⟩⟩

/-- The tree on the taxa `0, 1, 2` that groups `0` with `1`, as a network: root `0` with children
`1` and `4`, and vertex `1` with children `2` and `3`; the leaves `2`, `3`, `4` carry the taxa
`0`, `1`, `2`. -/
private def treeNet : Network := ⟨5, 0, [(0, 1), (0, 4), (1, 2), (1, 3)], [2, 3, 4]⟩

private theorem treeNet_no_arc_into_root {u : ℕ} : ¬ Arc treeNet u 0 := by
  simp [arc_iff, treeNet]

private theorem treeNet_no_path_to_root {v : ℕ} {p : List ℕ} (h : DirectedPath treeNet v 0 p) :
    False := by
  obtain ⟨hh, hl, hlen, -, hc⟩ := directedPath_iff.mp h
  cases p with
  | nil => simp at hh
  | cons x l =>
    have hne : l ≠ [] := by rintro rfl; simp at hlen
    have hlast : (x :: l).getLast (List.cons_ne_nil _ _) = 0 := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl
      exact Option.some.inj hl
    have hall := List.IsChain.backwards_cons_induction (fun y => y = 0) l hc hlast
      (by
        intro y z hyz hz
        subst hz
        exact absurd hyz treeNet_no_arc_into_root)
      rfl
    obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hxy : Arc treeNet x y := (List.isChain_cons_cons.mp hc).1
    have hy : y = 0 := hall y (by simp)
    subst hy
    exact treeNet_no_arc_into_root hxy

/-- `treeNet` displays the tree on the taxa `0, 1, 2` that groups `0` with `1`. -/
example : DisplaysTree treeNet (Finset.range 3) groups01 :=
  displaysTree_iff.mpr ⟨⟨.node (.node (.leaf 0) (.leaf 1)) (.leaf 2), by decide⟩,
    isBinaryRefinement_iff.mpr (by decide), displays_iff.mpr ⟨0, _,
      .node _ _ 0 1 4 [0, 1] [0, 4] _ _
        (.node _ _ 1 2 3 [1, 2] [1, 3] _ _ (.leaf 0 2 rfl) (.leaf 1 3 rfl)
          (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, treeNet]⟩)
          (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, treeNet]⟩)
          (by simp only [pathArcs_def]; decide))
        (.leaf 2 4 rfl)
        (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, treeNet]⟩)
        (directedPath_iff.mpr ⟨rfl, rfl, by decide, by decide, by simp [arc_iff, treeNet]⟩)
        (by simp only [pathArcs_def]; decide)⟩⟩

private theorem directedPath_reflTransGen {N : Network} {u w : ℕ} {p : List ℕ}
    (h : DirectedPath N u w p) : Relation.ReflTransGen (Arc N) u w := by
  obtain ⟨hh, hl, -, -, hc⟩ := directedPath_iff.mp h
  cases p with
  | nil => simp at hh
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl
    exact List.relationReflTransGen_of_exists_isChain_cons l hc (Option.some.inj hl)

private theorem directedPath_arc {N : Network} {u w : ℕ} {p : List ℕ}
    (h : DirectedPath N u w p) : ∃ b, Arc N u b := by
  obtain ⟨hh, -, hlen, -, hc⟩ := directedPath_iff.mp h
  rcases p with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp at hh
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact ⟨y, (List.isChain_cons_cons.mp hc).1⟩

private theorem embeds_subtreeAt {N : Network} {T : PlaneTree ℕ} {v : ℕ} {E : Finset (ℕ × ℕ)}
    (h : Embeds N T v E) : ∀ {p : List Bool} {s : PlaneTree ℕ}, T.subtreeAt p = some s →
      p ≠ [] → ∃ u a q E', Embeds N s a E' ∧ DirectedPath N u a q := by
  induction h with
  | leaf x v hx =>
    intro p s hs hp
    cases p with
    | nil => exact absurd rfl hp
    | cons c p => simp [PlaneTree.subtreeAt] at hs
  | node l r v a b p q E F hl hr hp hq hd ihl ihr =>
    intro p' s hs hp'
    cases p' with
    | nil => exact absurd rfl hp'
    | cons c p' =>
      cases c with
      | false =>
        simp only [PlaneTree.subtreeAt] at hs
        cases p' with
        | nil =>
          simp only [PlaneTree.subtreeAt, Option.some.injEq] at hs
          subst hs
          exact ⟨v, a, p, E, hl, hp⟩
        | cons d p'' => exact ihl hs (List.cons_ne_nil _ _)
      | true =>
        simp only [PlaneTree.subtreeAt] at hs
        cases p' with
        | nil =>
          simp only [PlaneTree.subtreeAt, Option.some.injEq] at hs
          subst hs
          exact ⟨v, b, q, F, hr, hq⟩
        | cons d p'' => exact ihr hs (List.cons_ne_nil _ _)

private theorem treeNet_reach_four {s : PlaneTree ℕ} {a : ℕ} {E : Finset (ℕ × ℕ)}
    (h : Embeds treeNet s a E) : 2 ∈ s.leaves → Relation.ReflTransGen (Arc treeNet) a 4 := by
  induction h with
  | leaf x v hx =>
    intro h2
    simp only [PlaneTree.leaves, Multiset.mem_singleton] at h2
    subst h2
    have hv : v = 4 := by simpa [treeNet] using hx.symm
    subst hv
    exact .refl
  | node l r v a b p q E F hl hr hp hq hd ihl ihr =>
    intro h2
    simp only [PlaneTree.leaves, Multiset.mem_add] at h2
    rcases h2 with h2 | h2
    · exact (directedPath_reflTransGen hp).trans (ihl h2)
    · exact (directedPath_reflTransGen hq).trans (ihr h2)

private theorem treeNet_eq_of_reach_four {a : ℕ} (h : Relation.ReflTransGen (Arc treeNet) a 4) :
    a = 0 ∨ a = 4 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr rfl
  | head hac _ ih =>
    rcases ih with rfl | rfl
    · exact absurd hac treeNet_no_arc_into_root
    · left
      simpa [arc_iff, treeNet] using hac

/-- `treeNet` does not display the tree on the taxa `0, 1, 2` that groups `1` with `2`. -/
example : ¬ DisplaysTree treeNet (Finset.range 3) groups12 := by
  intro hD
  obtain ⟨T', hT', hT'D⟩ := displaysTree_iff.mp hD
  obtain ⟨v, E, hE⟩ := displays_iff.mp hT'D
  obtain ⟨p, -, hs⟩ := isBinaryRefinement_iff.mp hT' {1, 2} (by decide)
  obtain ⟨s, hsub, hs⟩ := Option.map_eq_some_iff.mp hs
  have hp : p ≠ [] := by
    rintro rfl
    simp only [PlaneTree.subtreeAt, Option.some.injEq] at hsub
    subst hsub
    rw [T'.property] at hs
    simp only [Finset.val_toFinset] at hs
    exact absurd hs (by decide)
  obtain ⟨u, a, q, E', hs', hq⟩ := embeds_subtreeAt hE hsub hp
  cases s with
  | leaf x =>
    have hcard := congrArg Finset.card hs
    simp [PlaneTree.leaves] at hcard
  | node l r =>
    have h2 : 2 ∈ (PlaneTree.node l r).leaves := by
      rw [← Multiset.mem_toFinset, hs]
      decide
    obtain ⟨c, hc⟩ : ∃ c, Arc treeNet a c := by
      cases hs' with
      | node _ _ _ _ _ p₁ _ _ _ _ _ hp₁ _ _ => exact directedPath_arc hp₁
    rcases treeNet_eq_of_reach_four (treeNet_reach_four hs' h2) with rfl | rfl
    · exact treeNet_no_path_to_root hq
    · simp [arc_iff, treeNet] at hc

/-! ### The value sets -/

/-- `0` is the hybridisation number of a tree-child network on the taxa `0, 1` that displays the
two-leaf tree. -/
example : 0 ∈ treeChildHybridizationNumbers 2 {twoLeaves} :=
  mem_treeChildHybridizationNumbers.mpr ⟨cherryNet, cherryNet_isNetwork, cherryNet_treeChild,
    fun _ hT => Finset.mem_singleton.mp hT ▸ cherryNet_displays, cherryNet_hybridization⟩

/-- `1` is the hybridisation number of a tree-child network on the taxa `0, 1, 2` that displays the
tree grouping `0` with `1` and the tree grouping `1` with `2`. -/
example : 1 ∈ treeChildHybridizationNumbers 3 {groups01, groups12} := by
  refine mem_treeChildHybridizationNumbers.mpr
    ⟨retNet, retNet_isNetwork, retNet_treeChild, ?_, retNet_hybridization⟩
  intro T hT
  rcases Finset.mem_insert.mp hT with rfl | hT
  · exact retNet_displays01
  · exact Finset.mem_singleton.mp hT ▸ retNet_displays12

/-- `1` is the hybridisation number of a phylogenetic network on the taxa `0, 1, 2` that displays
the tree grouping `0` with `1` and the tree grouping `1` with `2`. -/
example : 1 ∈ hybridizationNumbers 3 {groups01, groups12} := by
  refine mem_hybridizationNumbers.mpr ⟨retNet, retNet_isNetwork, ?_, retNet_hybridization⟩
  intro T hT
  rcases Finset.mem_insert.mp hT with rfl | hT
  · exact retNet_displays01
  · exact Finset.mem_singleton.mp hT ▸ retNet_displays12

/-- The sequence `(0, 1), (1, -)` is a cherry-picking sequence of the two-leaf tree, of weight
`0`. -/
example : (0 : ℤ) ∈ cherryPickingWeights 2 {twoLeaves} :=
  mem_cherryPickingWeights.mpr ⟨⟨[(0, 1)], 1⟩,
    by rw [isCherryPickingSequence_iff]; simp only [pickCherry_def]; decide,
    by rw [weight_def]; decide⟩

/-- With the taxa `0, 1` and no trees, the one-entry sequence `(0, -)` is a cherry-picking
sequence, of weight `-1`. -/
example : (-1 : ℤ) ∈ cherryPickingWeights 2 ∅ :=
  mem_cherryPickingWeights.mpr ⟨⟨[], 0⟩, by rw [isCherryPickingSequence_iff]; decide,
    by rw [weight_def]; decide⟩

/-- With the taxa `0, 1` and no trees, no natural number is both the least hybridisation number
of a tree-child network that displays the trees and the least weight of a cherry-picking
sequence. -/
example : ¬ ∃ m : ℕ, IsLeast (treeChildHybridizationNumbers 2 ∅) m ∧
    IsLeast (cherryPickingWeights 2 ∅) (m : ℤ) := by
  rintro ⟨m, hm, hs⟩
  have h0 : 0 ∈ treeChildHybridizationNumbers 2 ∅ :=
    mem_treeChildHybridizationNumbers.mpr
      ⟨cherryNet, cherryNet_isNetwork, cherryNet_treeChild, by simp, cherryNet_hybridization⟩
  have hm0 : m ≤ 0 := hm.2 h0
  have hneg : (m : ℤ) ≤ -1 := hs.2 (mem_cherryPickingWeights.mpr
    ⟨⟨[], 0⟩, by rw [isCherryPickingSequence_iff]; decide, by rw [weight_def]; decide⟩)
  omega

/-! ### The decision problem -/

/-- The two-leaf tree as an instance's list of clusters. -/
private abbrev twoLeavesList : List (List ℕ) := [[0, 1], [0], [1]]

/-- For every bound, the instance made of the two-leaf tree is feasible. -/
private theorem twoLeaves_feasible (k : ℕ) :
    MinimumTreeChildHybridizationFeasible (2, [twoLeavesList], k) := by
  refine minimumTreeChildHybridizationFeasible_iff.mpr
    ⟨cherryNet, cherryNet_isNetwork, cherryNet_treeChild, ?_, ?_⟩
  · intro T hT
    have hc : clusterSet twoLeavesList = twoLeaves := by rw [clusterSet_def]; decide
    rw [List.mem_singleton.mp hT, hc]
    exact cherryNet_displays
  · rw [cherryNet_hybridization]
    exact Nat.zero_le k

/-- The decision problem accepts the encoding of an instance exactly when the instance is well
formed and feasible. -/
example (i : MinimumTreeChildHybridizationInstance) :
    minimumTreeChildHybridizationDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumTreeChildHybridizationFeasible i := by
  simp [minimumTreeChildHybridizationDec_def, bitDecode_bitEncode]

/-- The decision problem accepts the encoding of the instance made of the two-leaf tree with
bound `1`. -/
example : minimumTreeChildHybridizationDec
    (bitEncode ((2, [twoLeavesList], 1) : MinimumTreeChildHybridizationInstance)) = true := by
  have hw : WellFormed (2, [twoLeavesList], 1) := by
    rw [wellFormed_iff]; simp only [clusterSet_def]; unfold IsHierarchy; decide
  simp [minimumTreeChildHybridizationDec_def, bitDecode_bitEncode, hw, twoLeaves_feasible 1]

/-- With bound `0`, the instance made of the two-leaf tree is feasible, and the decision problem
rejects its encoding. -/
example : MinimumTreeChildHybridizationFeasible (2, [twoLeavesList], 0) ∧
    minimumTreeChildHybridizationDec
      (bitEncode ((2, [twoLeavesList], 0) : MinimumTreeChildHybridizationInstance)) = false := by
  refine ⟨twoLeaves_feasible 0, ?_⟩
  have hw : ¬ WellFormed (2, [twoLeavesList], 0) := fun h =>
    absurd (wellFormed_iff.mp h).2.2 (by decide)
  simp [minimumTreeChildHybridizationDec_def, bitDecode_bitEncode, hw]

/-- The decision problem rejects the encoding of the instance with the taxa `0, 1`, one tree given
by the clusters `{0}` and `{1}` only, without the full leaf set `{0, 1}`, and bound `1`. -/
example : minimumTreeChildHybridizationDec
    (bitEncode ((2, [[[0], [1]]], 1) : MinimumTreeChildHybridizationInstance)) = false := by
  have hw : ¬ WellFormed (2, [[[0], [1]]], 1) := by
    rw [wellFormed_iff]; simp only [clusterSet_def]; unfold IsHierarchy; decide
  simp [minimumTreeChildHybridizationDec_def, bitDecode_bitEncode, hw]

end DomainsTest.Biology.Phylogenetics.LeafAddedCherryPickingTest
