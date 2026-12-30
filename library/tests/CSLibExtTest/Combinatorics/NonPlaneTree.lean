/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.NonPlaneTree
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Tests for rooted non-plane trees

Reordering is allowed at every vertex, not only at the root, and never changes the shape below a
vertex. There are no, one, one, two and four rooted non-plane trees with zero to four vertices.
Four vertices give five plane trees, of which two are identified.
-/

namespace CSLibExtTest.NonPlaneTree

open Cslib.Combinatorics
open Cslib.Algorithms.Lean.EulerTourTree (Tree)

private abbrev node (cs : List (Tree Unit)) : Tree Unit := .node () cs

-- One vertex, and the paths and the star with two or three vertices.
private abbrev leaf : Tree Unit := node []
private abbrev path₂ : Tree Unit := node [leaf]
private abbrev path₃ : Tree Unit := node [path₂]
private abbrev star₃ : Tree Unit := node [leaf, leaf]

private theorem perm_nodes {a b : Tree Unit} : ReorderEquiv (node [a, b]) (node [b, a]) :=
  reorderEquiv_node_iff.2 ⟨Equiv.swap 0 1, fun i => by fin_cases i <;> exact .refl _⟩

private theorem length_eq {ss ts : List (Tree Unit)} (h : ReorderEquiv (node ss) (node ts)) :
    ss.length = ts.length :=
  Fin.equiv_iff_eq.1 ⟨(reorderEquiv_node_iff.1 h).choose⟩

-- The class forgets the order of the children of the root.
example : node [leaf, path₂] ≠ node [path₂, leaf] ∧
    NonPlaneTree.mk (node [leaf, path₂]) = NonPlaneTree.mk (node [path₂, leaf]) :=
  ⟨by simp, NonPlaneTree.mk_eq_mk_iff.2 perm_nodes⟩

-- It also forgets the order at a vertex other than the root.
example : NonPlaneTree.mk (node [node [leaf, path₂]]) =
    NonPlaneTree.mk (node [node [path₂, leaf]]) :=
  NonPlaneTree.mk_eq_mk_iff.2 <| reorderEquiv_node_iff.2
    ⟨Equiv.refl _, fun i => by fin_cases i; exact perm_nodes⟩

private theorem path₃_ne_star₃ : ¬ ReorderEquiv path₃ star₃ := fun h => by
  simpa using length_eq h

-- Equal sizes and equal numbers of root subtrees, of the same sizes, do not suffice.
private theorem planted_path₃_ne_star₃ : ¬ ReorderEquiv (node [path₃]) (node [star₃]) := fun h => by
  obtain ⟨σ, hσ⟩ := reorderEquiv_node_iff.1 h
  have hσ0 : σ 0 = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact path₃_ne_star₃ (by simpa [hσ0] using hσ 0)

-- The one-vertex tree is related only to itself.
example {t : Tree Unit} : ReorderEquiv leaf t ↔ t = leaf := by
  obtain ⟨⟨⟩, ts⟩ := t
  refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
  rw [List.eq_nil_of_length_eq_zero (length_eq h).symm]

/-! ### The numbers of trees with at most four vertices -/

private theorem size_ne_zero (t : Tree Unit) : t.size ≠ 0 :=
  t.size_pos.ne'

private theorem size_eq_one {t : Tree Unit} : t.size = 1 ↔ t = leaf := by
  obtain ⟨⟨⟩, _ | ⟨a, cs⟩⟩ := t
  · simp [Tree.size]
  · have := a.size_pos
    simp [Tree.size]
    omega

private theorem size_eq_two {t : Tree Unit} : t.size = 2 ↔ t = path₂ := by
  obtain ⟨⟨⟩, _ | ⟨a, _ | ⟨b, cs⟩⟩⟩ := t
  · simp [Tree.size]
  · simp [Tree.size, ← size_eq_one]
    omega
  · have := a.size_pos
    have := b.size_pos
    simp [Tree.size]
    omega

private theorem size_eq_three {t : Tree Unit} : t.size = 3 ↔ t = path₃ ∨ t = star₃ := by
  obtain ⟨⟨⟩, _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩⟩ := t
  · simp [Tree.size]
  · simp [Tree.size, ← size_eq_two]
    omega
  · have := a.size_pos
    have := b.size_pos
    simp [Tree.size, ← size_eq_one]
    omega
  · have := a.size_pos
    have := b.size_pos
    have := c.size_pos
    simp [Tree.size]
    omega

private theorem size_eq_four {t : Tree Unit} : t.size = 4 ↔ t = node [path₃] ∨ t = node [star₃] ∨
    t = node [leaf, path₂] ∨ t = node [path₂, leaf] ∨ t = node [leaf, leaf, leaf] := by
  obtain ⟨⟨⟩, _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, cs⟩⟩⟩⟩⟩ := t
  · simp [Tree.size]
  · simp [Tree.size, ← size_eq_three]
    omega
  · have := a.size_pos
    have := b.size_pos
    simp [Tree.size, ← size_eq_one, ← size_eq_two]
    omega
  · have := a.size_pos
    have := b.size_pos
    have := c.size_pos
    simp [Tree.size, ← size_eq_one]
    omega
  · have := a.size_pos
    have := b.size_pos
    have := c.size_pos
    have := d.size_pos
    simp [Tree.size]
    omega

-- The layer of the class at size `n` is the image of the plane trees with `n` vertices.
private theorem layer_eq (n : ℕ) :
    {x : NonPlaneTree | nonPlaneTreeClass.size x = n} = NonPlaneTree.mk '' {t | t.size = n} := by
  ext x
  obtain ⟨t, rfl⟩ := NonPlaneTree.mk_surjective x
  constructor
  · exact fun h => ⟨t, h, rfl⟩
  · rintro ⟨s, hs, hst⟩
    exact (congrArg NonPlaneTree.size hst).symm.trans hs

example : {x : NonPlaneTree | nonPlaneTreeClass.size x = 0} = ∅ := by
  simp [layer_eq, size_ne_zero]

example : {x : NonPlaneTree | nonPlaneTreeClass.size x = 1}.ncard = 1 := by
  simp [layer_eq, size_eq_one]

example : {x : NonPlaneTree | nonPlaneTreeClass.size x = 2}.ncard = 1 := by
  simp [layer_eq, size_eq_two]

example : {x : NonPlaneTree | nonPlaneTreeClass.size x = 3}.ncard = 2 := by
  have h : {t : Tree Unit | t.size = 3} = {path₃, star₃} := Set.ext fun _ => size_eq_three
  rw [layer_eq, h, Set.image_pair, Set.ncard_pair]
  exact fun h => path₃_ne_star₃ (NonPlaneTree.mk_eq_mk_iff.1 h)

-- Of the five plane trees with four vertices, the two with root subtrees of sizes one and two
-- become equal.
example : {t : Tree Unit | t.size = 4}.ncard = 5 ∧
    {x : NonPlaneTree | nonPlaneTreeClass.size x = 4}.ncard = 4 := by
  have h : {t : Tree Unit | t.size = 4} = {node [path₃], node [star₃], node [leaf, path₂],
      node [path₂, leaf], node [leaf, leaf, leaf]} := Set.ext fun _ => size_eq_four
  have hswap : NonPlaneTree.mk (node [path₂, leaf]) = NonPlaneTree.mk (node [leaf, path₂]) :=
    NonPlaneTree.mk_eq_mk_iff.2 perm_nodes
  have hne {ss ts : List (Tree Unit)} (hl : ss.length ≠ ts.length) :
      NonPlaneTree.mk (node ss) ≠ NonPlaneTree.mk (node ts) :=
    fun h => hl (length_eq (NonPlaneTree.mk_eq_mk_iff.1 h))
  have hplanted : NonPlaneTree.mk (node [path₃]) ≠ NonPlaneTree.mk (node [star₃]) :=
    fun h => planted_path₃_ne_star₃ (NonPlaneTree.mk_eq_mk_iff.1 h)
  constructor
  · rw [h]
    repeat rw [Set.ncard_insert_of_notMem (by simp)]
    simp
  · rw [layer_eq, h]
    simp only [Set.image_insert_eq, Set.image_singleton, hswap, Set.insert_idem]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair (hne (by simp))]
    · simp [hne]
    · simp [hne, hplanted]

end CSLibExtTest.NonPlaneTree
