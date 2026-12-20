/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StableModelExistenceMemNP
import CSLibExt.Logics.Propositional.StableModelExamples

/-!
# STABLE MODEL EXISTENCE NP membership tests

The tests decide the program `a₀ ← not a₁`, `a₁ ← not a₀`, which has the stable model `{0}`, and
the program `a₀ ← not a₀`, which has no stable model, from the facts of
`CSLibExt.Logics.Propositional.StableModelExamples`. They extract the verifier that NP membership
provides, as the tests of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` do.
-/

namespace CSLibExtTest.Complexity.NPComplete.StableModelExistenceMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

example : stableModelExistenceDec ∈ Cslib.Complexity.NP := stableModelExistence_mem_NP

-- `a₀ ← not a₁`, `a₁ ← not a₀` has the stable model `{0}`.
private theorem mutualNegation_accepted :
    stableModelExistenceDec
      (bitEncode ([(0, [], [1]), (1, [], [0])] : StableModelExistenceInstance)) = true := by
  simp only [stableModelExistenceDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨{0}, (stableModels_mutual_negation_zero_one.1 {0}).2 (Or.inl rfl)⟩

-- `a₀ ← not a₀` has no stable model, so its encoding is rejected.
private theorem selfNegation_rejected :
    stableModelExistenceDec
      (bitEncode ([(0, [], [0])] : StableModelExistenceInstance)) = false := by
  simp only [stableModelExistenceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun ⟨M, hM⟩ => (selfNegation_no_stableModel 0).1 M hM

-- The verifier accepts a short certificate for the mutual-negation program and rejects every
-- short certificate for the self-negating one, a decodable program without stable models.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
        (bitEncode ([(0, [], [1]), (1, [], [0])] : StableModelExistenceInstance)).length ∧
      R (bitEncode ([(0, [], [1]), (1, [], [0])] : StableModelExistenceInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval
        (bitEncode ([(0, [], [0])] : StableModelExistenceInstance)).length →
      R (bitEncode ([(0, [], [0])] : StableModelExistenceInstance), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := stableModelExistence_mem_NP
  refine ⟨p, R, hR, (h _).mp mutualNegation_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode ([(0, [], [0])] : StableModelExistenceInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [selfNegation_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.StableModelExistenceMemNP
