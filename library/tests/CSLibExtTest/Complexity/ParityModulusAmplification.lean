/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ParityModulusAmplificationRuntime

/-! # Tests for count-preserving formula operations and modulus amplification -/

open scoped BigOperators

namespace Cslib.Complexity.ParityModulusAmplification

private def positive : Formula := ⟨1, .input 0⟩
private def negative : Formula := ⟨1, .not (.input 0)⟩
private def twoChoices : Formula := ⟨1, .const true⟩

-- The variables are separate, so these literals do not contradict one another.
example : modelCount (multiply positive negative) = 1 := by decide +kernel

-- Without pinning the inactive branch, both sums over unequal arities overcount.
example : modelCount (add positive fourChoices) = 5 ∧
    modelCount (add fourChoices positive) = 5 := by decide +kernel

private theorem count_positive : modelCount positive = 1 := by decide +kernel
private theorem count_two : modelCount twoChoices = 2 := by decide +kernel

-- A nontrivial input count distinguishes the quartic from a scaled cube.
example : modelCount (round twoChoices) = 80 := by
  rw [modelCount_round, count_two]
  decide

-- A non-power-of-two target exponent still gets enough rounds.
example : (modelCount (amplify positive 2) : ℤ) ≡ -1 [ZMOD 8] := by
  simpa [parityResidue, count_positive] using modelCount_amplify_modEq positive 2

example : (modelCount (amplify twoChoices 2) : ℤ) ≡ 0 [ZMOD 8] := by
  simpa [parityResidue, count_two] using modelCount_amplify_modEq twoChoices 2

private def choices (b : Bool) : Formula := if b then positive else twoChoices

-- A single odd seed already prevents the amplified sum from vanishing modulo four.
example : ¬((∑ b : Bool, (modelCount (amplify (choices b) 1) : ℤ)) ≡ 0 [ZMOD 4]) := by
  rw [show (4 : ℤ) = 2 ^ (1 + 1 : ℕ) by decide,
    sum_amplified_modEq_zero_iff 1 choices (by decide)]
  intro h
  simpa [choices, count_positive] using h true

open _root_.Cslib.Complexity.ParityModulusAmplification.Runtime in
-- The first field encodes the modulus parameter itself, not a precomputed round count.
example : (encodeAmplificationInput (negative, 5)).take 6 =
    [true, true, true, true, true, false] := by decide +kernel

open _root_.Cslib.Complexity.ParityModulusAmplification.Runtime in
example : encodeAmplificationInput (positive, 3) ≠ encodeAmplificationInput (negative, 3) :=
  by decide +kernel

open _root_.Cslib.Complexity.ParityModulusAmplification.Runtime in
example : decodeAmplificationInput (encodeAmplificationInput (negative, 3)) = some (negative, 3) :=
  decodeAmplificationInput_encodeAmplificationInput _

open _root_.Cslib.Complexity.ParityModulusAmplification.Runtime in
-- A complete body with one frame is rejected when the header declares zero frames.
example : decodeFramed (header 1 ++ header 0 ++ encodeBody positive.body) = none :=
  by decide +kernel

open _root_.Cslib.Complexity.ParityModulusAmplification.Runtime in
example : decodeAmplificationInput (encodeAmplificationInput (negative, 0) ++ [true]) = none :=
  by decide +kernel

open _root_.Cslib.Complexity.ParityModulusAmplification.Runtime in
-- Obtain the canonical time witness and the number-theoretic guarantees for the same function.
example :
    (@MetaMathlibExt.ComplexityTheory.IsPolyTime (Formula × Nat) Formula amplificationInputEncoding
      framedEncoding (fun fm => amplify fm.1 fm.2)) ∧
      (modelCount (amplify positive 2) : Int) ≡ -1 [ZMOD 8] := by
  refine ⟨isPolyTime_amplify, ?_⟩
  simpa [parityResidue, count_positive] using modelCount_amplify_modEq positive 2

end Cslib.Complexity.ParityModulusAmplification
