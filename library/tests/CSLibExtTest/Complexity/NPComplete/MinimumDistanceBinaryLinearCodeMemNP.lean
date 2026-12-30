/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCodeMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# MINIMUM DISTANCE OF A BINARY LINEAR CODE NP membership tests

The tests decide the code with the two rows `(1)` and `(1)` and the bounds `2` and `1`, and they
extract the verifier that NP membership provides: it accepts a short certificate for the first
instance and rejects every certificate for the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumDistanceBinaryLinearCodeMemNP

open Matrix
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCode
open MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes (coeffMatrix)

-- The instance and the proofs of its two decisions are adapted from `twoOnes`,
-- `twoOnes_two_feasible`, `twoOnes_one_infeasible` and the examples after them in
-- `CSLibExtTest.Complexity.NPComplete.MinimumDistanceBinaryLinearCodeDefs`.
/-- Two rows `(1)` and `(1)`, the all-zero `y = (0)`, and the bound `K`. -/
private abbrev pairRows (K : ℕ) : MinimumDistanceBinaryLinearCodeInstance :=
  ([[true], [true]], [false], K)

/-- `x = (1, 1)` is a nonzero codeword of weight `2`. -/
private theorem pairRows_two_accepted :
    minimumDistanceBinaryLinearCodeDec (bitEncode (pairRows 2)) = true := by
  have hw : WellFormed (pairRows 2) := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes.WellFormed
    decide
  have hf : MinimumDistanceBinaryLinearCodeFeasible (pairRows 2) := by
    refine ⟨![1, 1], by decide, by decide, ?_⟩
    ext c
    fin_cases c
    simp [vecMul, dotProduct, coeffMatrix, Fin.sum_univ_two]
    decide
  simp [minimumDistanceBinaryLinearCodeDec, bitDecode_bitEncode, hw, hf]

/-- Each nonzero `x` of weight at most `1` gives `x A = 1`. -/
private theorem pairRows_one_rejected :
    minimumDistanceBinaryLinearCodeDec (bitEncode (pairRows 1)) = false := by
  have hf : ¬ MinimumDistanceBinaryLinearCodeFeasible (pairRows 1) := by
    unfold MinimumDistanceBinaryLinearCodeFeasible
    decide
  simp [minimumDistanceBinaryLinearCodeDec, bitDecode_bitEncode, hf]

-- Adapted from the last example of
-- `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (pairRows 2)).length ∧
      R (bitEncode (pairRows 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (pairRows 1)).length →
      R (bitEncode (pairRows 1), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumDistanceBinaryLinearCode_mem_NP
  refine ⟨p, R, hR, (h _).mp pairRows_two_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (pairRows 1), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [pairRows_one_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumDistanceBinaryLinearCodeMemNP
