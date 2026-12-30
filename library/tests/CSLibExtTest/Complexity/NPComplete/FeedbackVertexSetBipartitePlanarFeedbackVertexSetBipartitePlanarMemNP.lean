/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarFeedbackVertexSetBipartitePlanarMemNP

/-!
# Certificates on encoded graphs
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace FeedbackVertexSetBipartitePlanarFeedbackVertexSetBipartitePlanarMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory Complexity.NPComplete
open FeedbackVertexSet (FeedbackVertexSetInstance FeedbackVertexSetFeasible)
open FeedbackVertexSetBipartitePlanar

private theorem encoded :
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    ∀ i : FeedbackVertexSetInstance, WellFormed i ∧ FeedbackVertexSetFeasible i ↔
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ V (bitEncode i, w) := by
  obtain ⟨p, V, hp, h⟩ := feedbackVertexSetBipartitePlanar_mem_NP
  exact ⟨p, V, hp, fun i => by
    simpa [feedbackVertexSetBipartitePlanarDec] using h (bitEncode i)⟩

-- Even when the budget allows a deletion, listing both directions of an edge
-- prevents any bounded certificate from being accepted.
private def doubled : FeedbackVertexSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0), (1, 0)], 1)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∀ i : FeedbackVertexSetInstance, WellFormed i ∧ FeedbackVertexSetFeasible i ↔
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ V (bitEncode i, w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode doubled).length →
      V (bitEncode doubled, w) = false := by
  obtain ⟨p, V, hp, hv⟩ := encoded
  refine ⟨p, V, hp, hv, fun w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  have ok := ((hv doubled).mpr ⟨w, hw, h⟩).1.1.1
  exact (ok.2 (0, 1) (by decide)).2.2.2 (by decide)

end FeedbackVertexSetBipartitePlanarFeedbackVertexSetBipartitePlanarMemNP
end CSLibExtTest.Complexity.NPComplete
