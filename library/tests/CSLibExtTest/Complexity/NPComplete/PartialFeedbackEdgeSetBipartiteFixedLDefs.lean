/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartialFeedbackEdgeSetBipartiteFixedLDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartialFeedbackEdgeSetBipartiteFixedL

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge, bound `1`. -/
private abbrev edge : BipartiteFixedLInstance := (2, [(0, 1)], 1)

/-- The triangle, bound `1`. -/
private abbrev triangle : BipartiteFixedLInstance := (3, [(0, 1), (1, 2), (0, 2)], 1)

example (L : ℕ) (i : BipartiteFixedLInstance) :
    bipartiteFixedLDec L (bitEncode i) = true ↔
      WellFormed i L ∧ PartialFeedbackEdgeSet.PartialFeedbackEdgeSetFeasible (withBound i L) := by
  simp [bipartiteFixedLDec, bitDecode_bitEncode]

/-- The edge is bipartite: color each vertex by its index. -/
private theorem edge_wellFormed : WellFormed edge 2 :=
  ⟨by unfold PartialFeedbackEdgeSet.WellFormed; decide,
    ⟨SimpleGraph.Coloring.mk (fun v => v) fun h => (PartialFeedbackEdgeSet.Graph _).ne_of_adj h⟩⟩

/-- With `L = 2` no cycle counts, so the empty edge set is a witness. -/
private theorem edge_feasible :
    PartialFeedbackEdgeSet.PartialFeedbackEdgeSetFeasible (withBound edge 2) :=
  ⟨∅, by simp, by simp, fun _ c hc hl => absurd (hc.three_le_length.trans hl) (by decide)⟩

/-- `bipartiteFixedLDec 2` accepts the encoding of `edge`. -/
example : bipartiteFixedLDec 2 (bitEncode edge) = true := by
  simp [bipartiteFixedLDec, bitDecode_bitEncode, edge_wellFormed, edge_feasible]

/-- The triangle is well formed for the parent problem but not bipartite. -/
example :
    PartialFeedbackEdgeSet.WellFormed (withBound triangle 3) ∧ ¬ WellFormed triangle 3 := by
  refine ⟨by unfold PartialFeedbackEdgeSet.WellFormed; decide, fun ⟨_, ⟨C⟩⟩ => ?_⟩
  have adj : ∀ a b : Fin 3, a ≠ b →
      (PartialFeedbackEdgeSet.Graph (withBound triangle 3)).Adj a b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [PartialFeedbackEdgeSet.Graph, Cslib.Complexity.Karp.edgeGraph]
  have key : ∀ c : Fin 3 → Fin 2, ¬ (c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2) := by decide
  exact key C ⟨C.valid (adj 0 1 (by decide)), C.valid (adj 1 2 (by decide)),
    C.valid (adj 0 2 (by decide))⟩

/-- `bipartiteFixedLDec 3` rejects the edge: well-formedness keeps `L ≤ n`. -/
example : bipartiteFixedLDec 3 (bitEncode edge) = false := by
  have hw : ¬ WellFormed edge 3 := fun h =>
    absurd h.1 (by unfold PartialFeedbackEdgeSet.WellFormed; decide)
  simp [bipartiteFixedLDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example (L : ℕ) : bipartiteFixedLDec L [true] = false := by
  have h : bitDecode (α := BipartiteFixedLInstance) [true] = none := rfl
  simp [bipartiteFixedLDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartialFeedbackEdgeSetBipartiteFixedL
