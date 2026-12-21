/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ProgressionFourierThreshold

#print axioms MathlibExt.NumberTheory.progression_of_fourier_threshold

-- The conclusion also applies to the composite odd modulus nine.
example (A : Finset (ZMod 9))
    (h : ∀ χ : AddChar (ZMod 9) ℂ, χ ≠ 1 → ‖∑ x ∈ A, χ x‖ < (A.card : ℝ)^2/9 - 1) :
    ∃ x ∈ A, ∃ r : ZMod 9, r ≠ 0 ∧ x+r ∈ A ∧ x+2 • r ∈ A :=
  MathlibExt.NumberTheory.progression_of_fourier_threshold (by decide) (by decide) A h
