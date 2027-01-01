/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetLineGraphPlanarCubicBipartiteFeedbackVertexSetLineGraphPlanarCubicBipartiteMemNP

/-!
# Tests for the restricted feedback vertex set verifier
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace
  FeedbackVertexSetLineGraphPlanarCubicBipartiteFeedbackVertexSetLineGraphPlanarCubicBipartiteMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete
open FeedbackVertexSet (FeedbackVertexSetInstance FeedbackVertexSetFeasible)
open FeedbackVertexSetLineGraphPlanarCubicBipartite

-- On the promised class the verifier characterizes feasibility alone. The same verifier
-- must reject every bounded certificate for a string that fails to decode.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∀ i : FeedbackVertexSetInstance, WellFormed i →
      (FeedbackVertexSetFeasible i ↔
        ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ V (bitEncode i, w))) ∧
    (∀ x, bitDecode (α := FeedbackVertexSetInstance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false) := by
  obtain ⟨p, V, hv, h⟩ := feedbackVertexSetLineGraphPlanarCubicBipartite_mem_NP
  refine ⟨p, V, hv, ?_, ?_⟩
  · intro i hi
    simpa [feedbackVertexSetLineGraphPlanarCubicBipartiteDec, bitDecode_bitEncode, hi]
      using h (bitEncode i)
  · intro x hx w hw
    apply Bool.eq_false_iff.mpr
    intro accept
    have yes := (h x).mpr ⟨w, hw, accept⟩
    simp [feedbackVertexSetLineGraphPlanarCubicBipartiteDec, hx] at yes

-- An edge and its reverse violate the input convention independently of the budget.
example (k : ℕ) : feedbackVertexSetLineGraphPlanarCubicBipartiteDec
    (bitEncode ((4, [(0, 1), (1, 2), (1, 0), (2, 3)], k) : FeedbackVertexSetInstance)) =
      false := by
  simp [feedbackVertexSetLineGraphPlanarCubicBipartiteDec, bitDecode_bitEncode, WellFormed,
    FeedbackVertexSet.WellFormed]

end
  FeedbackVertexSetLineGraphPlanarCubicBipartiteFeedbackVertexSetLineGraphPlanarCubicBipartiteMemNP
end CSLibExtTest.Complexity.NPComplete
