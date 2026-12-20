/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwoDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutCographsWeightsOneTwoInstance) :
    maxCutCographsWeightsOneTwoDec (bitEncode i) = true ↔ WellFormed i ∧
        MaxCutCographsWeightsOneTwoFeasible i := by
  simp [maxCutCographsWeightsOneTwoDec, bitDecode_bitEncode]

/-- A pattern with more vertices than the graph is not an induced subgraph of it. -/
private theorem not_indContained_of_card {a b : ℕ} (hab : b < a) (H : SimpleGraph (Fin a))
    (G : SimpleGraph (Fin b)) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The edges of the weighted list drop the weights. -/
example : edges ((2, [(0, 1, 2)], 2) : MaxCutCographsWeightsOneTwoInstance) = [(0, 1)] := rfl

/-- One edge of weight `2` is cut by `{0}`, reaching `K = 2`: the decision problem accepts. -/
example : maxCutCographsWeightsOneTwoDec (bitEncode ((2, [(0, 1, 2)],
    2) : MaxCutCographsWeightsOneTwoInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1, 2)], 2) : MaxCutCographsWeightsOneTwoInstance) :=
    ⟨by unfold MaxCut.WellFormed; decide, by decide, not_indContained_of_card (by decide) _ _,
      by decide⟩
  have hf : MaxCutCographsWeightsOneTwoFeasible ((2, [(0, 1, 2)],
      2) : MaxCutCographsWeightsOneTwoInstance) :=
    ⟨{0}, by decide, [(0, 1, 2)], by decide, by decide, by decide⟩
  simp [maxCutCographsWeightsOneTwoDec, bitDecode_bitEncode, hw, hf]

/-- One edge of weight `1` gives a cut of weight at most `1 < 2`: the decision problem rejects. -/
example : WellFormed ((2, [(0, 1, 1)], 2) : MaxCutCographsWeightsOneTwoInstance) ∧
    maxCutCographsWeightsOneTwoDec (bitEncode ((2, [(0, 1, 1)],
        2) : MaxCutCographsWeightsOneTwoInstance)) = false := by
  have hf : ¬ MaxCutCographsWeightsOneTwoFeasible ((2, [(0, 1, 1)],
      2) : MaxCutCographsWeightsOneTwoInstance) := by
    rintro ⟨S, -, cut, hsub, hK, -⟩
    rcases List.sublist_singleton.mp hsub with rfl | rfl <;> simp at hK
  exact ⟨⟨by unfold MaxCut.WellFormed; decide, by decide, not_indContained_of_card (by decide) _ _,
      by decide⟩, by simp [maxCutCographsWeightsOneTwoDec, bitDecode_bitEncode, hf]⟩

/-- A weight of `3` is cut by `{0}` and reaches `K = 2`, but weights must be `1` or `2`. -/
example : MaxCutCographsWeightsOneTwoFeasible ((2, [(0, 1, 3)],
    2) : MaxCutCographsWeightsOneTwoInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 3)], 2) : MaxCutCographsWeightsOneTwoInstance) :=
  ⟨⟨{0}, by decide, [(0, 1, 3)], by decide, by decide, by decide⟩,
      fun h => absurd h.2.1 (by decide)⟩

/-- The path `0 - 1 - 2 - 3` with unit weights and `K = 3`. -/
private abbrev path : MaxCutCographsWeightsOneTwoInstance := (4, [(0, 1, 1), (1, 2, 1), (2, 3,
    1)], 3)

/-- The bipartition `{0, 2}` cuts all three edges of the path, but the path is an induced `P_4`,
not a cograph: the decision problem rejects it. -/
example : MaxCutCographsWeightsOneTwoFeasible path ∧
    maxCutCographsWeightsOneTwoDec (bitEncode path) = false := by
  have hg : Graph path = SimpleGraph.pathGraph 4 := by
    ext u v
    simp only [Graph, edges, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hw : ¬ WellFormed path := fun h => h.2.2.1 (by rw [hg])
  exact ⟨⟨{0, 2}, by decide, [(0, 1, 1), (1, 2, 1), (2, 3, 1)], by decide, by decide, by decide⟩,
    by simp [maxCutCographsWeightsOneTwoDec, bitDecode_bitEncode, hw]⟩

/-- The bound `K = 0` is met by the empty cut, but `K` must be positive. -/
example : MaxCutCographsWeightsOneTwoFeasible ((1, [], 0) : MaxCutCographsWeightsOneTwoInstance) ∧
    ¬ WellFormed ((1, [], 0) : MaxCutCographsWeightsOneTwoInstance) :=
  ⟨⟨∅, by decide, [], by decide, le_rfl, by simp⟩, fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : maxCutCographsWeightsOneTwoDec [true] = false := by
  have h : bitDecode (α := MaxCutCographsWeightsOneTwoInstance) [true] = none := rfl
  simp [maxCutCographsWeightsOneTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo
