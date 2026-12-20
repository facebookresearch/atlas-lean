/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.PathsBetween
import Mathlib.Tactic.FinCases

/-!
# Tests for paths between two vertices of a finite digraph

Path sets of the complete acyclic digraph on three vertices (two paths from `0` to `2`, lists
against the edges or with a wrong endpoint excluded), the one-vertex path from a vertex to
itself, reachability of a path's end, and edges and acyclicity of the path graph.
-/

@[expose] public section

open Digraph

namespace MathlibExtTest.Combinatorics.Digraph.PathsBetween

/-- The complete acyclic digraph on three vertices: `0 → 1`, `0 → 2`, `1 → 2`. -/
def G3 : _root_.Digraph (Fin 3) where
  Adj i j := i < j

instance : DecidableRel G3.Adj := fun i j => inferInstanceAs (Decidable (i < j))

example : [0, 1, 2] ∈ G3.pathsBetween 0 2 := by
  rw [mem_pathsBetween]
  refine ⟨?_, by decide, rfl, rfl⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨by decide, by decide⟩

example : [0, 2] ∈ G3.pathsBetween 0 2 := by
  rw [mem_pathsBetween]
  refine ⟨?_, by decide, rfl, rfl⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  decide

/-- A list against the edges is not a path. -/
example : [0, 2, 1] ∉ G3.pathsBetween 0 1 := by
  rw [mem_pathsBetween]
  rintro ⟨h, -⟩
  simp only [List.isChain_cons_cons] at h
  exact absurd h.2.1 (by decide)

/-- A list with the wrong first vertex is not a path from `0`. -/
example : [1, 2] ∉ G3.pathsBetween 0 2 := by
  rw [mem_pathsBetween]
  rintro ⟨-, -, h, -⟩
  exact absurd h (by decide)

/-- A list with a repeated vertex is not a path. -/
example : [0, 1, 0, 2] ∉ G3.pathsBetween 0 2 := by
  rw [mem_pathsBetween]
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

example : G3.pathsBetween 1 1 = {[1]} := pathsBetween_self G3 1

/-- The middle vertex of the path `0 → 1 → 2` reaches its end. -/
example : Relation.ReflTransGen G3.Adj 1 2 := by
  have hp : [0, 1, 2] ∈ G3.pathsBetween 0 2 := by
    rw [mem_pathsBetween]
    refine ⟨?_, by decide, rfl, rfl⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by decide, by decide⟩
  exact reflTransGen_of_mem_pathsBetween hp (by simp)

example : (pathGraph 2).Adj 0 1 := by decide

/-- The path graph has no edge that skips a vertex. -/
example : ¬ (pathGraph 2).Adj 0 2 := by decide

/-- A direct jump is not a path of the path graph. -/
example : [0, 2] ∉ (pathGraph 2).pathsBetween 0 2 := by
  rw [mem_pathsBetween]
  rintro ⟨h, -⟩
  simp only [List.isChain_cons_cons] at h
  exact absurd h.1 (by decide)

example : [0, 1, 2] ∈ (pathGraph 2).pathsBetween 0 2 := by
  rw [mem_pathsBetween]
  refine ⟨?_, by decide, rfl, rfl⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨by decide, by decide⟩

example : ¬ Relation.TransGen (pathGraph 3).Adj 2 2 := pathGraph_isAcyclic 3 2

end MathlibExtTest.Combinatorics.Digraph.PathsBetween
