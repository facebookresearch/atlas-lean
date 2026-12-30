/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalMultiquadraticSupport

#print axioms IntermediateField.rational_multiquadratic_support_pairing
#print axioms IntermediateField.rational_multiquadratic_support_pairing_of_sq

open IntermediateField

-- In any field containing the rationals, a square root of one prime generates a quadratic field.
example {L : Type*} [Field L] [Algebra ℚ L] (r : Option Nat.Primes → L)
    (hr : ∀ v, r v ^ 2 = algebraMap ℚ L (v.elim (-1) fun p => (p.val : ℚ))) (p : Nat.Primes) :
    Module.finrank ℚ (adjoin ℚ (r '' ({some p} : Finset (Option Nat.Primes)))) = 2 := by
  obtain ⟨-, h, -⟩ := rational_multiquadratic_support_pairing_of_sq r hr {some p}
  exact h.trans (by rw [Finset.card_singleton, pow_one])

-- Without the square root of minus one, minus one stays a nonsquare.
example {L : Type*} [Field L] [Algebra ℚ L] (r : Option Nat.Primes → L)
    (hr : ∀ v, r v ^ 2 = algebraMap ℚ L (v.elim (-1) fun p => (p.val : ℚ))) (p : Nat.Primes) :
    ¬IsSquare (algebraMap ℚ (adjoin ℚ (r '' ({some p} : Finset (Option Nat.Primes)))) (-1)) := by
  obtain ⟨-, -, h, -⟩ := rational_multiquadratic_support_pairing_of_sq r hr {some p}
  intro hsq
  have := ((h (-1)).mp (by simpa using hsq)).1 (by simp)
  norm_num at this
