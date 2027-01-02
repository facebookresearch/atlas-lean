/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Hardness.PolyTime

/-!
# Tests: the pieces of the QMA-hardness map are polynomial-time
-/

@[expose] public section

namespace Cslib.Complexity.Classes.Tests.HardnessPolyTime

set_option autoImplicit false

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes (RatEnc)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.RatNormalize
open Cslib.Complexity.Classes.QMA Cslib.Complexity.Classes.QMA.Hardness

/-! Ceilings of rationals from their reduced form. -/

example : ⌈(7 / 2 : ℚ)⌉₊ = 4 := by
  rw [natCeil_eq_ite]
  norm_num

example : ⌈(-3 / 2 : ℚ)⌉₊ = 0 := by
  rw [natCeil_eq_ite]
  norm_num

/-! For a gap of $1/10$, ten zero terms; the number is polynomial-time in the gap. -/

example : padCount (1 / 10) = 10 := by norm_num [padCount]

example : PolyRaw (fun g : RatEnc => padCount (Cslib.Complexity.Classes.toRat g)) :=
  polyRaw_padCount PolyRat.val

/-! Powers of two with an exponent at most the input length. -/

example : PolyRaw (fun x : List Bool => 2 ^ x.length) :=
  polyRaw_two_pow PolyRaw.length Polynomial.X fun x => by
    simpa using PolyRaw.length_le_encode_list x

/-! The thresholds $A(T, P)$ and $B(T, P)$ at $T = 1$ and $P = 2$. -/

example : gapLow 1 2 = 1 / 8 := by norm_num [gapLow]

example : gapHigh 1 2 = 3 / 256 := by norm_num [gapHigh]

/-! The pieces for verifier data with a polynomial-time gate generator. -/

example (V : VerifierData) (n : ℕ) : V.threshold n = V.copies n / 2 + 1 := V.threshold_eq n

example (V : VerifierData) (hg : IsPolyTime V.gates) : PolyRaw V.ampGates :=
  V.polyRaw_ampGates hg

example (V : VerifierData) (hg : IsPolyTime V.gates) : PolyRat V.accuracy :=
  V.polyRat_accuracy hg

/-! The locality reduction is a polynomial-time reducer. -/

example : IsPolyTimeReducer LocalityReduction.reduce := isPolyTimeReducer_reduce

end Cslib.Complexity.Classes.Tests.HardnessPolyTime
