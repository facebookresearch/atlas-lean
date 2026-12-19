/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Fourier.AddCircle
import MathlibExt.Analysis.Fourier.AddCircle.CharacterSecondDerivative

open Complex Real

namespace MathlibExtTest.Analysis.Fourier.AddCircle.CharacterSecondDerivative

-- In the exponential form of the character, `x ↦ exp (2πinx/P)`.
example (P : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (deriv fun y : ℝ => cexp (2 * π * I * n * y / P))
      (-(2 * π * n / P) ^ 2 * cexp (2 * π * I * n * x / P)) x := by
  have h := (AddCircle.hasDerivAt_deriv_fourier P n).1 x
  simp only [fourier_coe_apply] at h
  exact h

-- For the period `2π` the eigenvalue is `n²`.
example (n : ℤ) (x : ℝ) :
    HasDerivAt (deriv fun y : ℝ => fourier n (y : AddCircle (2 * π)))
      (-(n : ℂ) ^ 2 * fourier n (x : AddCircle (2 * π))) x := by
  have h := (AddCircle.hasDerivAt_deriv_fourier (2 * π) n).1 x
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  convert h using 2
  push_cast
  field_simp

-- The character `n = 0` is constant, with second derivative `0`.
example (P x : ℝ) : HasDerivAt (deriv fun y : ℝ => fourier 0 (y : AddCircle P)) 0 x := by
  simpa using (AddCircle.hasDerivAt_deriv_fourier P 0).1 x

-- The endpoint conditions, for the period `1`.
example (n : ℤ) :
    fourier n ((0 : ℝ) : AddCircle (1 : ℝ)) = fourier n ((1 : ℝ) : AddCircle (1 : ℝ)) ∧
      deriv (fun y : ℝ => fourier n (y : AddCircle (1 : ℝ))) 0 =
        deriv (fun y : ℝ => fourier n (y : AddCircle (1 : ℝ))) 1 :=
  (AddCircle.hasDerivAt_deriv_fourier 1 n).2

end MathlibExtTest.Analysis.Fourier.AddCircle.CharacterSecondDerivative
