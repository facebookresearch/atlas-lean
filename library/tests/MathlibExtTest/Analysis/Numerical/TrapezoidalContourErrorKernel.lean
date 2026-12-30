/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Numerical.TrapezoidalContourErrorKernel

namespace MathlibExt.Analysis.Numerical.TrapezoidalContour

open Complex
open scoped Real

-- In the upper half-plane `u = -1/2`, so the kernel is the shifted cotangent plus one half.
example (n : ℕ) (z : ℂ) (hz : 0 < z.im) :
    errorKernel n z = (2 * I)⁻¹ * cot (π * n * z) + 1 / 2 := by
  simp [errorKernel, hz]

-- In the lower half-plane `u = 1/2`, so it is the shifted cotangent minus one half.
example (n : ℕ) (z : ℂ) (hz : z.im < 0) :
    errorKernel n z = (2 * I)⁻¹ * cot (π * n * z) - 1 / 2 := by
  simp [errorKernel, hz, hz.not_gt]

-- On the real axis `u = 0` by convention.
example (n : ℕ) (x : ℝ) : errorKernel n x = (2 * I)⁻¹ * cot (π * n * x) := by
  simp [errorKernel]

-- For `n = 0` the cotangent term vanishes (`cos 0 / sin 0 = 1 / 0 = 0`), leaving `-u`.
example : errorKernel 0 I = 1 / 2 := by
  simp [errorKernel, cot_eq_cos_div_sin]

example : errorKernel 0 (-I) = -(1 / 2) := by
  simp [errorKernel, cot_eq_cos_div_sin]

-- At a sample point `k / n` of the rule the kernel is `0` by the same conventions.
example (n : ℕ) (hn : n ≠ 0) (k : ℤ) : errorKernel n (k / n) = 0 := by
  have hs : sin (π * n * ((k : ℂ) / n)) = 0 := by
    rw [show (π : ℂ) * n * ((k : ℂ) / n) = k * π by field_simp]
    exact sin_int_mul_pi k
  simp [errorKernel, cot_eq_cos_div_sin, hs, Complex.div_im]

end MathlibExt.Analysis.Numerical.TrapezoidalContour
