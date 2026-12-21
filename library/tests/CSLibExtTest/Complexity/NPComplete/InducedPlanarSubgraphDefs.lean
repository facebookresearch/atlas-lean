/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InducedPlanarSubgraphDefs

namespace MetaMathlibExt.Complexity.NPComplete.InducedPlanarSubgraph

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
  (InducedSubgraphWithPropertyPiInstance WellFormed SimpleEdgeList Graph
    InducedSubgraphWithPropertyPiFeasible inducedSubgraphWithPropertyPiDec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and some
large enough induced subgraph is planar. -/
example (i : InducedSubgraphWithPropertyPiInstance) :
    inducedPlanarSubgraphDec (bitEncode i) = true ↔
      WellFormed i ∧ InducedSubgraphWithPropertyPiFeasible planarProperty i := by
  simp [inducedPlanarSubgraphDec, inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`, asking for at least two vertices. -/
private abbrev edge : InducedSubgraphWithPropertyPiInstance := (2, [(0, 1)], 2)

/-- Every graph on two vertices is planar: place the vertices at `0` and `1` on a line. -/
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

/-- The empty graph is planar: it has no vertex. -/
example : (⊥ : SimpleGraph (Fin 0)).IsPlanar := Or.inl fun ⟨v⟩ => v.elim0

/-- The instance `edge` is well formed. -/
example : WellFormed edge := by unfold WellFormed SimpleEdgeList; decide

/-- The single edge is feasible: both vertices induce a planar graph. -/
private theorem edge_feasible : InducedSubgraphWithPropertyPiFeasible planarProperty edge :=
  ⟨2, le_rfl, Function.Embedding.refl _, isPlanar_two _⟩

/-- The decision problem accepts the encoding of the single edge. -/
example : inducedPlanarSubgraphDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed SimpleEdgeList; decide
  simp [inducedPlanarSubgraphDec, inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode, hw,
    edge_feasible]

/-- It rejects a malformed feasible instance: with `K = 0` the empty induced subgraph is planar,
and only the requirement `0 < K` rejects it. -/
example : InducedSubgraphWithPropertyPiFeasible planarProperty (2, [(0, 1)], 0) ∧
    inducedPlanarSubgraphDec
      (bitEncode ((2, [(0, 1)], 0) : InducedSubgraphWithPropertyPiInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 0) : InducedSubgraphWithPropertyPiInstance) := by
    unfold WellFormed SimpleEdgeList; decide
  refine ⟨⟨0, le_rfl, ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩,
    Or.inl fun ⟨v⟩ => v.elim0⟩, ?_⟩
  simp [inducedPlanarSubgraphDec, inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode, hw]

/-- Malformed: `K = 3` exceeds the two vertices. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : InducedSubgraphWithPropertyPiInstance) := by
  unfold WellFormed SimpleEdgeList; decide

/-- Malformed: a loop. -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : InducedSubgraphWithPropertyPiInstance) := by
  unfold WellFormed SimpleEdgeList; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : inducedPlanarSubgraphDec [true] = false := by
  have h : bitDecode (α := InducedSubgraphWithPropertyPiInstance) [true] = none := rfl
  simp [inducedPlanarSubgraphDec, inducedSubgraphWithPropertyPiDec, h]

end MetaMathlibExt.Complexity.NPComplete.InducedPlanarSubgraph
