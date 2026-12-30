/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoring
import CSLibExt.Complexity.NPComplete.OddHoleThroughVertex
import CSLibExt.Computability.Complexity.Basic

/-! # Tests for the NP-completeness of ODD HOLE THROUGH A GIVEN VERTEX -/

namespace CSLibExtTest.Complexity.NPComplete.OddHoleThroughVertex

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance graphColoringDec)
open MetaMathlibExt.Complexity.NPComplete.OddHoleThroughVertex

-- The theorem has the stated form.
example :
    oddHoleThroughVertexDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L oddHoleThroughVertexDec :=
  oddHoleThroughVertex_npComplete

-- A problem in NP to which ODD HOLE THROUGH A GIVEN VERTEX reduces is NP-complete.
example {L : Cslib.Complexity.DecisionProblem} (hL : L ∈ Cslib.Complexity.NP)
    (h : Cslib.Complexity.PolyManyOneRed oddHoleThroughVertexDec L) :
    Cslib.Complexity.NPComplete L :=
  .mk hL (.of_polyManyOneRed oddHoleThroughVertex_npComplete.2 h)

private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)
private abbrev k4 : GraphColoringInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

private theorem adj_k4 : ∀ a b : Fin 4, a ≠ b → (GraphColoring.Graph k4).Adj a b := by
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

-- With three colors, a reduction from GRAPH COLORING accepts the triangle and rejects `K₄`, for
-- which two of the four vertices always get the same color.
example : ∃ f : List Bool → List Bool, (∀ x, graphColoringDec x = oddHoleThroughVertexDec (f x)) ∧
    oddHoleThroughVertexDec (f (bitEncode triangle)) = true ∧
      oddHoleThroughVertexDec (f (bitEncode k4)) = false := by
  obtain ⟨f, -, hf⟩ := oddHoleThroughVertex_npComplete.2 _ GraphColoring.graphColoring_npComplete.1
  refine ⟨f, hf, ?_, ?_⟩ <;> rw [← hf]
  · have hw : GraphColoring.WellFormed triangle := by unfold GraphColoring.WellFormed; decide
    have hc : GraphColoring.GraphColoringFeasible triangle := ⟨.mk id fun h => h.ne⟩
    simp [graphColoringDec, bitDecode_bitEncode, hw, hc]
  · have hc : ¬ GraphColoring.GraphColoringFeasible k4 := by
      rintro ⟨C⟩
      obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (α := Fin 4) C (by simp)
      exact C.valid (adj_k4 a b hab) h
    simp [graphColoringDec, bitDecode_bitEncode, hc]

end CSLibExtTest.Complexity.NPComplete.OddHoleThroughVertex
