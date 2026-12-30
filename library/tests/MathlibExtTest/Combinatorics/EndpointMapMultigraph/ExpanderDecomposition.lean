/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.EndpointMapMultigraph.ExpanderDecomposition

/-!
# Tests for expander decompositions

The ranges `0 < φ ≤ 1` and `0 ≤ ε` are part of both definitions, a strong decomposition is a
decomposition, the one-part partition of a one-vertex graph without edges is a
strong `(1, 0)`-expander decomposition, splitting the two endpoints of a single edge exceeds the
cut bound for `ε = 1`, and a graph without vertices has a strong decomposition.
-/

namespace EndpointMapMultigraphExpanderDecompositionTest

open EndpointMapMultigraph

/-- One vertex and no edges. -/
abbrev pointGraph : FiniteMultigraph where
  Vertex := Unit
  Edge := Empty
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := Empty.elim
  end₂ := Empty.elim

/-- No vertices and no edges. -/
abbrev emptyGraph : FiniteMultigraph where
  Vertex := Empty
  Edge := Empty
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := Empty.elim
  end₂ := Empty.elim

/-- A strong decomposition is a decomposition. -/
example (G : FiniteMultigraph) (φ ε : ℝ) (P : Finpartition (Finset.univ : Finset G.Vertex))
    (h : G.IsStrongExpanderDecomposition φ ε P) : G.IsExpanderDecomposition φ ε P :=
  h.1

/-- `φ = 0` is outside the range `0 < φ ≤ 1`. -/
example (G : FiniteMultigraph) (ε : ℝ) (P : Finpartition (Finset.univ : Finset G.Vertex)) :
    ¬ G.IsExpanderDecomposition 0 ε P :=
  fun h => lt_irrefl _ h.1

/-- `φ = 2` is outside the range `0 < φ ≤ 1`. -/
example (G : FiniteMultigraph) (ε : ℝ) (P : Finpartition (Finset.univ : Finset G.Vertex)) :
    ¬ G.IsExpanderDecomposition 2 ε P :=
  fun h => by linarith [h.2.1]

/-- A negative `ε` is outside the range `0 ≤ ε`, also for a graph without edges. -/
example (P : Finpartition (Finset.univ : Finset pointGraph.Vertex)) :
    ¬ pointGraph.IsExpanderDecomposition 1 (-1) P :=
  fun h => by linarith [h.2.2.1]

/-- A graph all of whose vertex sets have volume `0` has no admissible cut, so its conductance
is `1`. -/
theorem conductance_eq_one (G : FiniteMultigraph) (h : ∀ S, G.volume S = 0) :
    G.conductance = 1 := by
  classical
  unfold FiniteMultigraph.conductance
  dsimp only
  split_ifs with hne
  swap
  · rfl
  exfalso
  obtain ⟨x, hx⟩ := hne
  obtain ⟨⟨S, hS⟩, -, -⟩ := Finset.mem_image.mp hx
  have h1 := (Finset.mem_filter.mp hS).2.1
  rw [h S] at h1
  exact lt_irrefl _ h1

/-- The one-part partition of a one-vertex graph without edges is a strong `(1, 0)`-expander
decomposition: the induced graph and the degree-preserving induced graph on its part both have no
edges, so both have conductance `1`. -/
example : pointGraph.IsStrongExpanderDecomposition 1 0
    (Finpartition.indiscrete (by simp : (Finset.univ : Finset pointGraph.Vertex) ≠ ⊥)) := by
  refine ⟨⟨one_pos, le_rfl, le_rfl, fun X hX => ?_, ?_⟩, fun X hX => ?_⟩
  · rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hX
    subst hX
    rw [conductance_eq_one]
    intro S
    simp only [FiniteMultigraph.volume, EndpointMapMultigraph.volume,
      EndpointMapMultigraph.weightedDegree]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun e _ => e.1.elim
  · simp [FiniteMultigraph.cutSize]
    exact Finset.eq_empty_of_isEmpty _
  · rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hX
    subst hX
    rw [conductance_eq_one]
    intro S
    simp only [FiniteMultigraph.volume, EndpointMapMultigraph.volume,
      EndpointMapMultigraph.weightedDegree]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun e _ => ?_
    rcases e with e | ⟨v, i⟩
    · exact e.1.elim
    · have h0 : pointGraph.boundaryDegree Finset.univ v.val = 0 := by
        simp [FiniteMultigraph.boundaryDegree, Finset.eq_empty_of_isEmpty]
      exact absurd i.2 (by omega)

/-- Splitting the two endpoints of a single edge gives no `(φ, 1)`-expander decomposition: each
part cuts the edge, so the cut sizes sum to `2`, more than `1` times the one edge. -/
example (φ : ℝ) :
    ¬ (FiniteMultigraph.mk Bool Unit inferInstance inferInstance inferInstance inferInstance
        (fun _ => false) (fun _ => true)).IsExpanderDecomposition φ 1 ⊥ := by
  rintro ⟨-, -, -, -, h⟩
  rw [Finpartition.parts_bot] at h
  simp [FiniteMultigraph.cutSize, EndpointMapMultigraph.cut] at h
  norm_num at h

/-- A graph without vertices has a strong `(1, 0)`-expander decomposition: its partition has no
parts. -/
example (P : Finpartition (Finset.univ : Finset emptyGraph.Vertex)) :
    emptyGraph.IsStrongExpanderDecomposition 1 0 P := by
  have hP : P.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr (by simp)
  refine ⟨⟨one_pos, le_rfl, le_rfl, ?_, ?_⟩, ?_⟩ <;> simp [hP]

end EndpointMapMultigraphExpanderDecompositionTest
