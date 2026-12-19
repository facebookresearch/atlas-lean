/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.LinearFeedbackShiftRegister
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tests for linear feedback shift registers

These tests exercise `Cslib.Crypto.LFSR.step`, `Cslib.Crypto.LFSR.output` and
`Cslib.Crypto.LFSR.output_recurrence` on a three-bit register with taps `{0, 2}` and seed
`[true, false, true]`. They check copying, feedback, XOR cancellation and several clocks,
derive the two-tap recurrence, and check empty taps with the same nonzero seed.

The fixtures `CSLibExtTest.Crypto.SymmetricKey.LinearFeedbackShiftRegisterTests.taps` and
`CSLibExtTest.Crypto.SymmetricKey.LinearFeedbackShiftRegisterTests.seed` specify this register.

## Main results

The examples verify both transition branches, the output stream, the two-tap recurrence,
and the empty-tap case.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023; J. L. Massey, “Shift-Register Synthesis and BCH Decoding”,
IEEE Transactions on Information Theory 15(1), 1969.
-/

public section

namespace CSLibExtTest.Crypto.SymmetricKey.LinearFeedbackShiftRegisterTests

open Cslib.Crypto.LFSR

private def taps : Finset (Fin 3) := {0, 2}

private def seed : Fin 3 → Bool := fun j => decide (j.val ≠ 1)

example : step 3 taps seed 0 = false ∧ step 3 taps seed 1 = true ∧
    step 3 taps seed 2 = false := by
  decide

example : step 3 taps (step 3 taps (step 3 taps seed)) 2 = true := by
  decide

example :
    [output 3 (by decide) taps seed 0, output 3 (by decide) taps seed 1,
      output 3 (by decide) taps seed 2, output 3 (by decide) taps seed 3,
      output 3 (by decide) taps seed 4, output 3 (by decide) taps seed 5,
      output 3 (by decide) taps seed 6] = [true, false, true, false, false, true, true] := by
  decide

example (i : ℕ) :
    output 3 (by decide) taps seed (i + 3) =
      output 3 (by decide) taps seed i + output 3 (by decide) taps seed (i + 2) := by
  simpa [taps] using output_recurrence 3 (by decide) taps seed i

example : output 3 (by decide) ∅ seed 0 = true ∧
    output 3 (by decide) ∅ seed 2 = true ∧ output 3 (by decide) ∅ seed 3 = false := by
  decide

example (i : ℕ) : output 3 (by decide) ∅ seed (i + 3) = false := by
  simpa only [Finset.sum_empty, Bool.zero_eq_false] using
    output_recurrence 3 (by decide) ∅ seed i

end CSLibExtTest.Crypto.SymmetricKey.LinearFeedbackShiftRegisterTests

end
