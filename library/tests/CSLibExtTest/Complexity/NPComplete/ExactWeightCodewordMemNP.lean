/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactWeightCodewordMemNP
import Mathlib.Tactic.FinCases

/-!
# EXACT-WEIGHT CODEWORD NP membership tests

The tests take the matrix with the two rows `(1)` and `(1)` and weight `2`, a yes-instance: the
vector `(1, 1)` has two ones and `1 + 1 ≡ 0 (mod 2)`. They take the matrix with the one row `(1)`
and weight `1`, a no-instance: the only vector with one one is `(1)`, and `1 ≢ 0 (mod 2)`. They
extract the verifier that NP membership provides, which accepts a short certificate of the first
instance and none of the second.

The extraction of the verifier follows the last example of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExactWeightCodewordMemNP

open Matrix
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword

-- Two rows `(1)`, weight `2`.
private abbrev twoRows : DecodingOfLinearCodes.DecodingOfLinearCodesInstance :=
  ([[true], [true]], [false], 2)

-- One row `(1)`, weight `1`.
private abbrev oneRow : DecodingOfLinearCodes.DecodingOfLinearCodesInstance :=
  ([[true]], [false], 1)

private theorem twoRows_accepted : exactWeightCodewordDec (bitEncode twoRows) = true := by
  classical
  simp only [exactWeightCodewordDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by simp, by decide⟩, by simp⟩, fun _ => 1, by decide, ?_⟩
  funext c
  fin_cases c
  simp [Matrix.vecMul, dotProduct, DecodingOfLinearCodes.coeffMatrix,
    DecodingOfLinearCodes.target]
  decide

private theorem oneRow_rejected : exactWeightCodewordDec (bitEncode oneRow) = false := by
  classical
  simp only [exactWeightCodewordDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, x, hx, hxA⟩
  have h := congrFun hxA 0
  simp [Matrix.vecMul, dotProduct, DecodingOfLinearCodes.coeffMatrix,
    DecodingOfLinearCodes.target] at h
  have h0 : x = 0 := funext fun r => by fin_cases r; exact h
  rw [h0, hammingNorm_zero] at hx
  exact absurd hx (by decide)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoRows).length ∧
      R (bitEncode twoRows, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode oneRow).length →
      R (bitEncode oneRow, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := exactWeightCodeword_mem_NP
  refine ⟨p, R, hR, (h _).mp twoRows_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode oneRow, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [oneRow_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ExactWeightCodewordMemNP
