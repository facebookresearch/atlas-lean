/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonianMemNP
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision

/-! # Tests for feedback vertex set certificates and the positive budget restriction -/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonian

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open FeedbackVertexSet (FeedbackVertexSetInstance)
open FeedbackVertexSetPlanarFourRegularHamiltonian

-- Any number of isolated vertices can be left in the forest with an empty deletion set.
example (n : ℕ) :
    let i : FeedbackVertexSetInstance := (n, [], 0)
    ∃ w : List Bool, w.length ≤ 72 * ((bitEncode i).length + 1) ^ 2 ∧
      FeedbackVertexSetTwoSubdivision.exists_forest_verifier.choose (bitEncode i, w) = true := by
  have hs := FeedbackVertexSetTwoSubdivision.exists_forest_verifier.choose_spec.2
  refine (hs _ (n, [], 0) (bitDecode_bitEncode _)).mp
    ⟨by simp [FeedbackVertexSet.WellFormed], ∅, by simp, ?_⟩
  intro v c hc
  have e := c.adj_snd hc.not_nil
  exact e.2.elim (by simp) (by simp)

-- A nonempty budget never fits the empty graph, and a zero budget is not positive.
example (K : ℕ) :
    feedbackVertexSetPlanarFourRegularHamiltonianDec
      (bitEncode ((0, [], K) : FeedbackVertexSetInstance)) = false := by
  classical
  rw [← Bool.not_eq_true]
  simp only [feedbackVertexSetPlanarFourRegularHamiltonianDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  rintro ⟨⟨⟨-, -, hk, hkn⟩, -⟩, -⟩
  exact Nat.lt_irrefl 0 (hk.trans_le hkn)

-- No polynomially bounded certificate of the supplied verifier can accept a decoding failure.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ x, feedbackVertexSetPlanarFourRegularHamiltonianDec x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval 0 → V ([], w) = false := by
  obtain ⟨p, V, hp, hs⟩ := feedbackVertexSetPlanarFourRegularHamiltonian_mem_NP
  refine ⟨p, V, hp, hs, fun w hw => ?_⟩
  rw [← Bool.not_eq_true]
  intro h
  have h' := (hs []).mpr ⟨w, hw, h⟩
  exact Bool.false_ne_true h'

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonian
