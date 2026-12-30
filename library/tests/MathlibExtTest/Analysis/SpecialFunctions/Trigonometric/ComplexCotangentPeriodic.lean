/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Trigonometric.ComplexCotangentPeriodic

/-! Tests for `MathlibExt.Complex.cot_add_pi_of_sin_ne_zero`.

* At $z = \pi / 2$, where $\sin z = 1$, the cotangent at $z + \pi$ is $\cot(\pi/2) = 0$.
* Applying the theorem twice gives the period $2\pi$ wherever $\sin z \neq 0$.
* At $z = 0$, where $\sin z = 0$, also $\sin(z + \pi) = 0$: the cotangent is not defined at
  $z + \pi$, so the hypothesis $\sin z \neq 0$ cannot be dropped from the definedness claim. -/

open Real MathlibExt.Complex

namespace MathlibExtTest.Analysis.SpecialFunctions.Trigonometric.ComplexCotangentPeriodic

-- At `z = π / 2` the cotangent at `z + π` is `cot (π / 2) = 0`.
example : Complex.cot ((π / 2 : ℂ) + π) = 0 := by
  have hs : Complex.sin (π / 2 : ℂ) ≠ 0 := by simp
  rw [(cot_add_pi_of_sin_ne_zero hs).2, Complex.cot_eq_cos_div_sin]
  simp

-- Applying the theorem twice gives the period `2π` wherever `sin z ≠ 0`.
example {z : ℂ} (hz : Complex.sin z ≠ 0) : Complex.cot (z + π + π) = Complex.cot z := by
  obtain ⟨h1, h2⟩ := cot_add_pi_of_sin_ne_zero hz
  rw [(cot_add_pi_of_sin_ne_zero h1).2, h2]

-- At `z = 0` also `sin (z + π) = 0`, so the definedness claim needs `sin z ≠ 0`.
example : Complex.sin ((0 : ℂ) + π) = 0 := by simp

end MathlibExtTest.Analysis.SpecialFunctions.Trigonometric.ComplexCotangentPeriodic
