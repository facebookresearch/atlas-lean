/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteMemNP

/-!
# Certificate tests for perfect elimination bipartite feedback vertex set
-/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete FeedbackVertexSetPerfectEliminationBipartite

-- One verifier works uniformly for every graph and every deletion budget.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    ∀ i : FeedbackVertexSet.FeedbackVertexSetInstance,
      (WellFormed i ∧ FeedbackVertexSet.FeedbackVertexSetFeasible i) ↔
        ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ V (bitEncode i, w) := by
  classical
  obtain ⟨p, V, hV, h⟩ := feedbackVertexSetPerfectEliminationBipartite_mem_NP
  exact ⟨p, V, hV, fun i => by
    simpa only [feedbackVertexSetPerfectEliminationBipartiteDec, bitDecode_bitEncode,
      decide_eq_true_eq] using h (bitEncode i)⟩

-- Bitstrings that decode to no instance get no accepted certificate of bounded length.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    ∀ x : List Bool, bitDecode (α := FeedbackVertexSet.FeedbackVertexSetInstance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hV, h⟩ := feedbackVertexSetPerfectEliminationBipartite_mem_NP
  refine ⟨p, V, hV, fun x hx w hw => ?_⟩
  have hn := h x
  simp only [feedbackVertexSetPerfectEliminationBipartiteDec, hx, Bool.false_eq_true, false_iff,
    not_exists, not_and] at hn
  exact Bool.eq_false_iff.mpr (hn w hw)
