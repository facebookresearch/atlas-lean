/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.MaximumCommonInducedSubgraphSatDecPolyManyOneRedMaximumCommonInducedSubgraph

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph

open Cslib.CookLevin

private def yesInput : List Bool := encodeCNF [[(0, true)], [(1, false)]]

private def noInput : List Bool := encodeCNF [[(0, true)], [(0, false)]]

/-- The same polynomial-time map preserves a satisfiable formula, a contradiction,
and a truncated input. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maximumCommonInducedSubgraphDec (f yesInput) = true ∧
    maximumCommonInducedSubgraphDec (f noInput) = false ∧
    maximumCommonInducedSubgraphDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maximumCommonInducedSubgraph
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, yesInput, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun x => decide (x = 0), ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by decide, by decide⟩
    · exact ⟨1, false, by decide, by decide⟩
  · rw [← h, noInput, ← Bool.not_eq_true, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have htrue := hv [(0, true)] (by simp)
    have hfalse := hv [(0, false)] (by simp)
    simp at htrue hfalse
    simp_all
  · rw [← h]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph
