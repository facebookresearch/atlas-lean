/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.EdgeWalkCover
import Mathlib.Tactic.FinCases

/-! # Edge safety on a chain with a loop at its middle vertex -/

namespace Digraph.EdgeWalkCoverTest

open scoped List
open Sum Relation

private def graph : Digraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b ≠ 0)

private theorem st : graph.IsSTGraph 0 2 where
  source := by simp [graph]
  source_unique := by simp only [graph]; decide
  sink := by simp [graph]
  sink_unique := by simp only [graph]; decide
  reaches_from_source a := by
    fin_cases a
    · exact .refl
    · exact .single (by simp [graph])
    · exact .tail (.single (b := 1) (by simp [graph])) (by simp [graph])
  reaches_to_sink a := by
    fin_cases a
    · exact .tail (.single (b := 1) (by simp [graph])) (by simp [graph])
    · exact .single (by simp [graph])
    · exact .refl

-- The last edge is not subdivided. Only the loop is required by the nonempty covers below.
private def D : Set (Fin 3 × Fin 3) := {(0, 1), (1, 1)}
private def first : D := ⟨(0, 1), by simp [D]⟩
private def loop : D := ⟨(1, 1), by simp [D]⟩

private theorem edges : ∀ e ∈ D, graph.Adj e.1 e.2 := by simp [D, graph]

-- Query the first edge, which is outside the covered set but forced by the source.
example : inr first ∈ (graph.subdivideEdges D).extension (inl 0) (inl 2) (inr loop) := by
  have h : graph.IsEdgeSafe 0 2 (Subtype.val '' {loop}) [first.val] := by
    intro P hP
    obtain ⟨w, hw, _⟩ := hP.2 _ ⟨loop, rfl, rfl⟩
    obtain ⟨hc, hh, ht⟩ := hP.1 w hw
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hh
    cases l with
    | nil => simp at ht
    | cons b l =>
      have hb : b = 1 := by simpa [graph] using (List.isChain_cons_cons.mp hc).1
      exact ⟨_, hw, by simp [first, hb]⟩
  simpa using (st.isEdgeSafe_iff edges {loop} [first]).mp h

-- One traversal of the required loop suffices. A repeated query must not reuse that traversal.
example : ¬ [inr loop, inr loop] <+
    (graph.subdivideEdges D).extension (inl 0) (inl 2) (inr loop) := by
  intro h
  have safe := (st.isEdgeSafe_iff edges {loop} [loop, loop]).mpr ⟨loop, rfl, h⟩
  have cover : graph.IsEdgeWalkCover 0 2 (Subtype.val '' {loop}) {[0, 1, 1, 2]} := by
    simp [IsEdgeWalkCover, IsWalkBetween, graph, loop, List.isChain_cons_cons]
  obtain ⟨w, hw, hsub⟩ := safe _ cover
  obtain rfl := Set.mem_singleton_iff.mp hw
  exact absurd hsub (by decide)

-- The empty set of walks is an empty-requirement cover, even for the empty query.
example : ¬ graph.IsEdgeSafe 0 2 ∅ [] := by
  intro h
  simpa using h ∅ (by simp [IsEdgeWalkCover])

end Digraph.EdgeWalkCoverTest
