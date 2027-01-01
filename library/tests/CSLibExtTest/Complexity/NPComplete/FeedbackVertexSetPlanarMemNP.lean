/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarMemNP

/-! # Tests for the planar feedback vertex set verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar

open BitstringEncoding
open FeedbackVertexSet (FeedbackVertexSetInstance)

-- The planarity check alone allows opposite arcs. The undirected language must reject them.
example : feedbackVertexSetPlanarDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : FeedbackVertexSetInstance)) = false := by
  have h : ¬ FeedbackVertexSet.WellFormed (2, [(0, 1), (1, 0)], 1) := by
    simp [FeedbackVertexSet.WellFormed]
  simp [feedbackVertexSetPlanarDec, WellFormed, h]

-- A single verifier supplies short witnesses even for arbitrarily many isolated vertices.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime V ∧
    (∀ x, feedbackVertexSetPlanarDec x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w)) ∧
    ∀ n : ℕ, 0 < n → let x := bitEncode ((n, [], 1) : FeedbackVertexSetInstance)
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) := by
  obtain ⟨p, V, hp, hV⟩ := feedbackVertexSetPlanar_mem_NP
  refine ⟨p, V, hp, hV, fun n hn => (hV _).mp ?_⟩
  simp only [feedbackVertexSetPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
  have noEdge {u v : Fin n} (e : (FeedbackVertexSet.Graph (n, [], 1)).Adj u v) : False :=
    e.2.elim (by simp) (by simp)
  refine ⟨⟨by simp [FeedbackVertexSet.WellFormed], .inr ?_, Nat.zero_lt_one, hn⟩, ∅, by simp, ?_⟩
  · exact ⟨fun v => (v.val, 0), fun _ _ e => Fin.ext (Nat.cast_injective (congrArg Prod.fst e)),
      fun _ _ h => (noEdge h).elim, fun _ _ _ _ h => (noEdge h).elim⟩
  · intro v c hc
    exact noEdge (c.adj_snd hc.not_nil)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar
