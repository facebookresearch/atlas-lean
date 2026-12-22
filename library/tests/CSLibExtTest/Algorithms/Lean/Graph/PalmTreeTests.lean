/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.PalmTree
import Mathlib.Tactic.FinCases

/-!
# Tests for palm trees

A triangle searched from `0`, with tree arcs `0 → 1 → 2` and the frond `2 ⇢ 0`, is a palm tree;
so is a tree arc `0 → 1` with the frond `1 ⇢ 0` against it, and a single vertex with no arcs.
Four non-examples each break one condition: a loop, even one that the frond condition would
accept (a frond to the vertex itself, along zero tree arcs); a frond to a vertex that is not an
ancestor; tree arcs that form a directed cycle (no root); and tree arcs that have a root and give
every other vertex one parent but leave the vertices disconnected.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.PalmTreeTests

open DepthFirstSearch StronglyConnectedLowlink PalmTree

/-! ### A triangle searched from `0` -/

private def pathArcs : List (Fin 3 × Fin 3) := [(1, 0), (2, 1)]

private def triangleFrond (v w : Fin 3) : Prop := v = 2 ∧ w = 0

private def triangle : Digraph (Fin 3) where
  Adj v w := (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 0)

private theorem pathArcs_reachable (v : Fin 3) :
    (SimpleGraph.fromRel fun v w => ParentRel pathArcs w v).Reachable 0 v := by
  have h01 : (SimpleGraph.fromRel fun v w => ParentRel pathArcs w v).Adj 0 1 := by
    simp [SimpleGraph.fromRel_adj, ParentRel, pathArcs]
  have h12 : (SimpleGraph.fromRel fun v w => ParentRel pathArcs w v).Adj 1 2 := by
    simp [SimpleGraph.fromRel_adj, ParentRel, pathArcs]
  fin_cases v
  · exact .refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable

/-- The triangle with tree arcs `0 → 1 → 2` and frond `2 ⇢ 0` is a palm tree. -/
example : IsPalmTree triangle pathArcs triangleFrond where
  loopless := by
    intro v
    fin_cases v <;> simp [triangle]
  adj_iff := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp [triangle, ParentRel, pathArcs, triangleFrond]
  not_frond_of_parentRel := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp [ParentRel, pathArcs, triangleFrond]
  preconnected := fun x y => (pathArcs_reachable x).symm.trans (pathArcs_reachable y)
  exists_root := by
    refine ⟨0, by simp [ParentRel, pathArcs], fun v hv => ?_⟩
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, by simp [ParentRel, pathArcs], fun u hu => by simpa [ParentRel, pathArcs] using hu⟩
    · exact ⟨1, by simp [ParentRel, pathArcs], fun u hu => by simpa [ParentRel, pathArcs] using hu⟩
  treeAncestor_of_frond := by
    rintro v w ⟨rfl, rfl⟩
    exact Relation.ReflTransGen.tail (b := 1) (.single (by simp [ParentRel, pathArcs]))
      (by simp [ParentRel, pathArcs])

/-! ### A frond against a tree arc -/

/-- With tree arc `0 → 1` and frond `1 ⇢ 0`, the directed graph has an arc each way between `0`
and `1`, and it is a palm tree. -/
example : IsPalmTree (⟨fun v w => v ≠ w⟩ : Digraph (Fin 2)) [(1, 0)] (fun v w => v = 1 ∧ w = 0)
    where
  loopless := fun _ h => h rfl
  adj_iff := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp [ParentRel]
  not_frond_of_parentRel := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp [ParentRel]
  preconnected := by
    have h : (SimpleGraph.fromRel fun v w => ParentRel [((1 : Fin 2), (0 : Fin 2))] w v).Adj 0 1 :=
      by simp [SimpleGraph.fromRel_adj, ParentRel]
    intro x y
    fin_cases x <;> fin_cases y
    · exact .refl _
    · exact h.reachable
    · exact h.reachable.symm
    · exact .refl _
  exists_root := by
    refine ⟨0, by simp [ParentRel], fun v hv => ?_⟩
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, by simp [ParentRel], fun u hu => by simpa [ParentRel] using hu⟩
  treeAncestor_of_frond := by
    rintro v w ⟨rfl, rfl⟩
    exact .single (by simp [ParentRel])

/-! ### A single vertex -/

/-- One vertex, no tree arcs and no fronds: a palm tree whose root is the vertex. -/
example : IsPalmTree (⟨fun _ _ => False⟩ : Digraph Unit) [] (fun _ _ => False) where
  loopless := fun _ h => h
  adj_iff := by simp [ParentRel]
  not_frond_of_parentRel := by simp
  preconnected := fun x y => by rw [Subsingleton.elim x y]
  exists_root := ⟨(), by simp [ParentRel], fun v hv => absurd (Subsingleton.elim v ()) hv⟩
  treeAncestor_of_frond := fun _ _ h => h.elim

/-! ### Non-examples -/

/-- A loop at the only vertex rules out a palm tree, whatever the tree arcs and fronds, although
as a frond it would lead to an ancestor of its tail, along zero tree arcs. -/
example (A : List (Unit × Unit)) (F : Unit → Unit → Prop) :
    ¬ IsPalmTree (⟨fun _ _ => True⟩ : Digraph Unit) A F :=
  fun h => h.loopless () trivial

private def starArcs : List (Fin 3 × Fin 3) := [(1, 0), (2, 0)]

/-- With tree arcs `0 → 1` and `0 → 2`, a frond `1 ⇢ 2` leads to a vertex that is not an ancestor
of `1`, whatever the directed graph. -/
example (P : Digraph (Fin 3)) : ¬ IsPalmTree P starArcs (fun v w => v = 1 ∧ w = 2) := by
  intro h
  rcases Relation.ReflTransGen.cases_head (h.treeAncestor_of_frond 1 2 ⟨rfl, rfl⟩) with
    h21 | ⟨c, hc, -⟩
  · exact absurd h21 (by decide)
  · revert hc
    fin_cases c <;> simp [ParentRel, starArcs]

private def cycleArcs : List (Fin 3 × Fin 3) := [(1, 0), (2, 1), (0, 2)]

/-- Tree arcs `0 → 1 → 2 → 0` enter every vertex, so no vertex is a root. -/
example (P : Digraph (Fin 3)) (F : Fin 3 → Fin 3 → Prop) : ¬ IsPalmTree P cycleArcs F := by
  intro h
  obtain ⟨r, hr, -⟩ := h.exists_root
  fin_cases r
  · exact hr 2 (by simp [ParentRel, cycleArcs])
  · exact hr 0 (by simp [ParentRel, cycleArcs])
  · exact hr 1 (by simp [ParentRel, cycleArcs])

private def splitArcs : List (Fin 4 × Fin 4) := [(1, 0), (2, 3), (3, 2)]

/-- With tree arcs `0 → 1`, `3 → 2` and `2 → 3`, the vertex `0` is entered by no tree arc and
every other vertex by exactly one. -/
example : ∃ r, (∀ u, ¬ ParentRel splitArcs r u) ∧ ∀ v, v ≠ r → ∃! u, ParentRel splitArcs v u := by
  refine ⟨0, by simp [ParentRel, splitArcs], fun v hv => ?_⟩
  fin_cases v
  · exact absurd rfl hv
  · exact ⟨0, by simp [ParentRel, splitArcs], fun u hu => by simpa [ParentRel, splitArcs] using hu⟩
  · exact ⟨3, by simp [ParentRel, splitArcs], fun u hu => by simpa [ParentRel, splitArcs] using hu⟩
  · exact ⟨2, by simp [ParentRel, splitArcs], fun u hu => by simpa [ParentRel, splitArcs] using hu⟩

/-- Those tree arcs leave `{0, 1}` and `{2, 3}` unconnected, so they form no palm tree. -/
example (P : Digraph (Fin 4)) (F : Fin 4 → Fin 4 → Prop) : ¬ IsPalmTree P splitArcs F := by
  intro h
  obtain ⟨p⟩ := h.preconnected 0 2
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart ({0, 1} : Set (Fin 4)) (by simp) (by simp)
  have hadj := d.adj
  revert hd₁ hd₂ hadj
  obtain ⟨⟨a, b⟩, _⟩ := d
  fin_cases a <;> fin_cases b <;> simp [SimpleGraph.fromRel_adj, ParentRel, splitArcs]

end Cslib.Algorithms.Lean.PalmTreeTests
