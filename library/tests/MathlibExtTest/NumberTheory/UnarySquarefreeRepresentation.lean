/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnarySquarefreeRepresentation
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Localization.Rat

open MathlibExt.NumberTheory

example : ¬∀ s : ℤ, (∃ x : ℚ, 4 * x ^ 2 = s) → ∃ y : ℤ, 4 * y ^ 2 = s := by
  intro H; have h := (unary_adc_iff_squarefree (R := ℤ) (K := ℚ) (a := 4) (by decide)).mp H
  exact (by rw [Int.isUnit_iff]; decide : ¬IsUnit (2 : ℤ)) (h 2 (by decide))

#print axioms unary_adc_iff_squarefree
