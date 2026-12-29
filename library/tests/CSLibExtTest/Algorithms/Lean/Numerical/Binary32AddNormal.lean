/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.Binary32AddNormal

/-! Nonvacuous applications of `Float32.Model.toRat?_add` to actual core-model operands. -/

namespace Float32.Model.AddNormalTests

open Cslib.Algorithms.Lean.FloatingPoint

/-- The largest and the smallest positive subnormals sum to the least positive normal number. -/
theorem add_two_subnormal_inputs :
    (Float32.Model.add (Float32.Model.ofBits 0x007fffff)
      (Float32.Model.ofBits 0x00000001)).toRat? =
        some (fl 24 ((8388607 : ℚ) * 2 ^ (-149 : ℤ) + (2 : ℚ) ^ (-149 : ℤ))) :=
  Float32.Model.toRat?_add _ _ _ _ (by rw [Float32.Model.toRat?_eq]; decide +kernel)
    (by rw [Float32.Model.toRat?_eq]; decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A negative zero operand. -/
theorem add_signed_zero_input :
    (Float32.Model.add (Float32.Model.ofBits 0x80000000)
      (Float32.Model.ofBits 0x00800000)).toRat? =
        some (fl 24 ((0 : ℚ) + (2 : ℚ) ^ (-126 : ℤ))) :=
  Float32.Model.toRat?_add _ _ _ _ (by rw [Float32.Model.toRat?_eq]; decide +kernel)
    (by rw [Float32.Model.toRat?_eq]; decide +kernel) (by decide +kernel) (by decide +kernel)

end Float32.Model.AddNormalTests
