/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge, bound `1`. -/
private abbrev edge : VertexCoverPlanarMaxDegreeThreeInstance := (2, [(0, 1)], 1)

example (i : VertexCoverPlanarMaxDegreeThreeInstance) :
    vertexCoverPlanarMaxDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ VertexCoverPlanarMaxDegreeThreeFeasible i := by
  simp [vertexCoverPlanarMaxDegreeThreeDec, bitDecode_bitEncode]

/-- Every graph on two vertices is drawn without crossings on a line. -/
private theorem isPlanar_two (G : SimpleGraph (Fin 2)) : G.IsPlanar := by
  refine Or.inr ⟨fun v => ((v : ℝ), 0), ?_, ?_, ?_⟩
  · intro a b h
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at h
    exact Fin.ext h
  · intro v w hvw h
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at h
    exact G.ne_of_adj hvw (Fin.ext h)
  · intro v w x y hvw hxy hne
    exfalso
    apply hne
    have h1 := G.ne_of_adj hvw
    have h2 := G.ne_of_adj hxy
    simp only [ne_eq, Fin.ext_iff] at h1 h2
    have := v.isLt; have := w.isLt; have := x.isLt; have := y.isLt
    ext z
    have := z.isLt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
    omega

/-- A vertex of a graph on two vertices has degree at most `1`. -/
private theorem degree_two (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] (v : Fin 2) :
    G.degree v ≤ 3 := by
  have := G.degree_lt_card_verts v
  simp at this
  omega

/-- One end of the edge covers it. -/
private theorem edge_feasible : VertexCoverPlanarMaxDegreeThreeFeasible edge := by
  refine ⟨{⟨0, by decide⟩}, (Finset.card_singleton _).le, fun u v huv => ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem edge_wellFormed : WellFormed edge :=
  ⟨by decide, isPlanar_two _, fun v => by classical exact degree_two _ v, by decide, by decide⟩

/-- The decision problem accepts the encoding of `edge`. -/
example : vertexCoverPlanarMaxDegreeThreeDec (bitEncode edge) = true := by
  simp [vertexCoverPlanarMaxDegreeThreeDec, bitDecode_bitEncode, edge_wellFormed, edge_feasible]

/-- The empty set covers no edge. -/
example : ¬ (Graph edge).IsVertexCover (∅ : Set (Fin 2)) := fun h => by
  have := @h ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  simp at this

/-- Malformed: the bound `3` exceeds the number of vertices. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : VertexCoverPlanarMaxDegreeThreeInstance) :=
  fun h => absurd h.2.2.2.2 (by decide)

/-- Malformed: the bound `0`, although the empty graph has the empty cover. -/
example : VertexCoverPlanarMaxDegreeThreeFeasible ((2, [], 0) :
      VertexCoverPlanarMaxDegreeThreeInstance) ∧
    ¬ WellFormed ((2, [], 0) : VertexCoverPlanarMaxDegreeThreeInstance) :=
  ⟨⟨∅, le_rfl, fun u v h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩,
    fun h => absurd h.2.2.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : vertexCoverPlanarMaxDegreeThreeDec [true] = false := by
  have h : bitDecode (α := VertexCoverPlanarMaxDegreeThreeInstance) [true] = none := rfl
  simp [vertexCoverPlanarMaxDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.VertexCoverPlanarMaxDegreeThree
