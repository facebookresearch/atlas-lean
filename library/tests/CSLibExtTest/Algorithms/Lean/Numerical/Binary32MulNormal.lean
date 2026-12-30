/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.Binary32MulNormal

/-! Nonvacuous applications of `Float32.Model.toRat?_mul` to actual core-model operands. -/

namespace Float32.Model.MulNormalTests

open Cslib.Algorithms.Lean.FloatingPoint

/-- The least positive subnormal times `2²³` is the least positive normal number. -/
theorem mul_subnormal_input :
    (Float32.Model.mul (Float32.Model.ofBits 0x00000001)
      (Float32.Model.ofBits 0x4b000000)).toRat? =
        some (fl 24 ((2 : ℚ) ^ (-149 : ℤ) * (8388608 : ℚ))) :=
  Float32.Model.toRat?_mul _ _ _ _ (by rw [Float32.Model.toRat?_eq]; decide +kernel)
    (by rw [Float32.Model.toRat?_eq]; decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A product of a value just above `1` and a negative value just below `-1` in magnitude. -/
theorem mul_negative_near_tie :
    (Float32.Model.mul (Float32.Model.ofBits 0x3f800001)
      (Float32.Model.ofBits 0xbf7fffff)).toRat? =
        some (fl 24 (((1 : ℚ) + (2 : ℚ) ^ (-23 : ℤ)) *
          -((1 : ℚ) - (2 : ℚ) ^ (-24 : ℤ)))) :=
  Float32.Model.toRat?_mul _ _ _ _ (by rw [Float32.Model.toRat?_eq]; decide +kernel)
    (by rw [Float32.Model.toRat?_eq]; decide +kernel) (by decide +kernel) (by decide +kernel)

end Float32.Model.MulNormalTests
