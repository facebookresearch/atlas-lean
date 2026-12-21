/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LinearArboricityTwoRecognitionMemNP

/-!
# Boundary cases for the linear arboricity verifier

The same verifier must handle arbitrarily many isolated vertices (including zero), reject
a loop, and reject a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.LinearArboricityTwoRecognitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition

private def isolated (n : ℕ) := bitEncode ((n, []) : LinearArboricityTwoRecognitionInstance)
private def loopInput := bitEncode ((1, [(0, 0)]) : LinearArboricityTwoRecognitionInstance)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ n, ∃ w, w.length ≤ p.eval (isolated n).length ∧ R (isolated n, w) = true) ∧
    (∀ x ∈ [loopInput, [true]], ¬∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) := by
  classical
  obtain ⟨p, R, hr, h⟩ := linearArboricityTwoRecognition_mem_NP
  refine ⟨p, R, hr, fun n => (h _).mp ?_, fun x hx hw => ?_⟩
  · simp only [isolated, linearArboricityTwoRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
    have hG : Graph (n, []) = ⊥ := by
      ext a b
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    have hF : IsLinearForest (⊥ : SimpleGraph (Fin n)) := by
      refine ⟨SimpleGraph.isAcyclic_bot, fun v => ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      simp
    exact ⟨by simp [WellFormed], ⊥, ⊥, disjoint_bot_left, by simp [hG], hF, hF⟩
  · have hy := (h x).mpr hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [loopInput, linearArboricityTwoRecognitionDec, WellFormed] at hy
    · have hd : bitDecode (α := LinearArboricityTwoRecognitionInstance) [true] = none := rfl
      simp [linearArboricityTwoRecognitionDec, hd] at hy

end CSLibExtTest.Complexity.NPComplete.LinearArboricityTwoRecognitionMemNP
