/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open Computability MetaMathlibExt.ComplexityTheory

-- False-ended payloads have an implicit high one. Thus `[false]` is two, not zero.
example : decodeNat (accum (run [false] [true, true])) =
    6 + decodeNat (factor (run [false] [true, true])) := by
  rw [run_eq, show decodeNat [false] * decodeNat [true, true] = 6 by decide]

example (a : List Bool) : decodeNat (accum (run a [])) = decodeNat (factor (run a [])) := by
  rw [run_eq, show decodeNat [] = 0 from rfl, Nat.mul_zero, Nat.zero_add]

-- The product test composes with splitting a raw pair of payloads.
example : IsPolyTime fun s => decide (decodeNat (firstFrame s) * decodeNat (firstFrame s) ≤
    decodeNat (afterFrame s) * decodeNat (afterFrame s)) :=
  polyNatMulLe polyFirstFrame polyFirstFrame polyAfterFrame polyAfterFrame

end Cslib.Complexity.PolynomialEncoding.FrameLoop
