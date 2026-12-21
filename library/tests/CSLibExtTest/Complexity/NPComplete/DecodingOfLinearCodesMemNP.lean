/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DecodingOfLinearCodesMemNP

/-!
# DECODING OF LINEAR CODES NP membership tests

The tests decide a yes-instance with a solution of one nonzero entry, a no-instance whose only
solution has two nonzero entries while the bound is one, the same instance with the bound two
written with two different bit strings, and an instance with no columns, and they extract the
verifier that NP membership provides. The extraction is adapted from the last test of
`CSLibExtTest/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DecodingOfLinearCodesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes

-- The rows `10`, `01` and `11`, the word `11` and the bound `1`: the third row alone gives `11`.
private def thirdRow : DecodingOfLinearCodesInstance :=
  ([[true, false], [false, true], [true, true]], [true, true], 1)

private theorem thirdRow_accepted : decodingOfLinearCodesDec (bitEncode thirdRow) = true := by
  have hw : WellFormed thirdRow := by
    unfold WellFormed thirdRow
    decide
  have hf : DecodingOfLinearCodesFeasible thirdRow := ⟨![0, 0, 1], by decide, by decide⟩
  simp [decodingOfLinearCodesDec, bitDecode_bitEncode, hw, hf]

-- The rows `10` and `01`, the word `11` and the bound `1`: the only solution is `(1, 1)`.
private def twoRows : DecodingOfLinearCodesInstance :=
  ([[true, false], [false, true]], [true, true], 1)

private theorem twoRows_rejected : decodingOfLinearCodesDec (bitEncode twoRows) = false := by
  have hf : ¬ DecodingOfLinearCodesFeasible twoRows := by
    unfold DecodingOfLinearCodesFeasible twoRows
    decide
  simp [decodingOfLinearCodesDec, bitDecode_bitEncode, hf]

-- With the bound `2` the rows `10` and `01` and the word `11` form a yes-instance. The bound `2` is
-- written `01` canonically and `0` otherwise, and both bit strings decode to the same instance.
private def twoRowsBoundTwo : DecodingOfLinearCodesInstance :=
  ([[true, false], [false, true]], [true, true], 2)

private theorem twoRowsBoundTwo_accepted :
    decodingOfLinearCodesDec (bitEncode twoRowsBoundTwo) = true := by
  have hw : WellFormed twoRowsBoundTwo := by
    unfold WellFormed twoRowsBoundTwo
    decide
  have hf : DecodingOfLinearCodesFeasible twoRowsBoundTwo := ⟨![1, 1], by decide, by decide⟩
  simp [decodingOfLinearCodesDec, bitDecode_bitEncode, hw, hf]

private def twoRowsBoundTwoAlt : List Bool :=
  delimit (bitEncode twoRowsBoundTwo.1) ++ delimit (bitEncode twoRowsBoundTwo.2.1) ++ [false]

example : bitEncode twoRowsBoundTwo ≠ twoRowsBoundTwoAlt ∧
    decodingOfLinearCodesDec twoRowsBoundTwoAlt = true := by
  have hd : bitDecode (α := DecodingOfLinearCodesInstance) twoRowsBoundTwoAlt =
      some twoRowsBoundTwo := by decide
  refine ⟨by decide, ?_⟩
  rw [← twoRowsBoundTwo_accepted]
  simp [decodingOfLinearCodesDec, bitDecode_bitEncode, hd]

-- Two rows with no entries and the empty word: the zero vector is a solution.
example : decodingOfLinearCodesDec
    (bitEncode (([[], []], [], 1) : DecodingOfLinearCodesInstance)) = true := by
  have hw : WellFormed (([[], []], [], 1) : DecodingOfLinearCodesInstance) := by
    unfold WellFormed
    decide
  have hf : DecodingOfLinearCodesFeasible (([[], []], [], 1) : DecodingOfLinearCodesInstance) :=
    ⟨0, by decide, by decide⟩
  simp [decodingOfLinearCodesDec, bitDecode_bitEncode, hw, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode thirdRow).length ∧
      R (bitEncode thirdRow, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode twoRows).length →
      R (bitEncode twoRows, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := decodingOfLinearCodes_mem_NP
  refine ⟨p, R, hR, (h _).mp thirdRow_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode twoRows, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [twoRows_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.DecodingOfLinearCodesMemNP
