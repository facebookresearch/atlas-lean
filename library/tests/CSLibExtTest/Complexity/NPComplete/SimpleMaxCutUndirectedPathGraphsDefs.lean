/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsDefs
import Mathlib.Tactic.FinCases

/-!
# SIMPLE MAX CUT for undirected path graphs: definitions

The single edge `{0, 1}` with bound `1` is a yes-instance; with bound `2` it is well formed but
no cut meets the bound; a bit string that does not decode is rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsDefs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs

/-- The edge `{0, 1}` on two vertices, with bound `K`. -/
private abbrev edge (K : ℕ) : MaxCutInstance := (2, [(0, 1)], K)

/-- Both vertices take the path made of the single vertex of the one-vertex tree. -/
private theorem edge_upg :
    MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph
    (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]) := by
  refine ⟨1, ⊥, .of_subsingleton, fun _ => {0}, fun _ => ⟨0, 0, .nil, .nil, rfl⟩, ?_⟩
  intro u v huv
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

private theorem edge_wf {K : ℕ} (hK : 0 < K) : WellFormed (edge K) :=
  ⟨by unfold MetaMathlibExt.Complexity.NPComplete.MaxCut.WellFormed edge; dsimp only; decide,
    edge_upg, hK⟩

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutUndirectedPathGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutUndirectedPathGraphsDec, bitDecode_bitEncode]

/-- Vertex `0` alone on one side cuts the edge, so the bound `1` is met. -/
example : simpleMaxCutUndirectedPathGraphsDec (bitEncode (edge 1)) = true := by
  have hf : MaxCutFeasible (edge 1) :=
    ⟨{0}, by decide, [(0, 1)], List.Sublist.refl _, le_rfl, by decide⟩
  simp [simpleMaxCutUndirectedPathGraphsDec, bitDecode_bitEncode, edge_wf one_pos, hf]

/-- A cut is a sublist of the single edge, so the well-formed bound `2` is never met. -/
example : WellFormed (edge 2) ∧
    simpleMaxCutUndirectedPathGraphsDec (bitEncode (edge 2)) = false := by
  have hf : ¬MaxCutFeasible (edge 2) := by
    rintro ⟨S, -, cut, hsub, hK, -⟩
    have := hsub.length_le
    simp only [List.length_cons, List.length_nil] at this hK
    omega
  exact ⟨edge_wf two_pos, by simp [simpleMaxCutUndirectedPathGraphsDec, bitDecode_bitEncode, hf]⟩

/-- A bit string made of one continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutUndirectedPathGraphsDec [true] = false := by
  simp [simpleMaxCutUndirectedPathGraphsDec,
    show bitDecode (α := MaxCutInstance) [true] = none from rfl]

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsDefs
