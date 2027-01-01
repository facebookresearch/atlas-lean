/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic

/-! # Tests of the binary arithmetic maps -/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt.ComplexityTheory Computability

example : IsPolyTime fun s => encodeNat (decodeNat (firstFrame s) *
    (decodeNat (afterFrame s) + decodeNat (afterFrame s))) := by
  simpa only [decode_encodeNat] using
    polyEncodeMul polyFirstFrame (polyEncodeAdd polyAfterFrame polyAfterFrame)

-- A noncanonical multiplier ending in zero acquires a leading one on normalization.
example : decodeNat [false, false] = 4 := by decide

-- Process the last two digits of 101 in base two, then idle at the final state.
example : step^[3] (state [false, true] 3 3) = state [] 3 15 := by decide

-- Even a nonempty digit string cannot force growth from an undersized accumulator.
example : step (state [true] 10 1) = state [true] 10 1 := by decide

example : step^[2] (state [true, false] 0 0) = state [] 0 0 := by decide

-- Signed arithmetic closure: `(a - b) * (a - b) ≤ a * a + b * b` is polynomial-time testable.
example : IsPolyTime fun s =>
    decide ((((decodeNat (firstFrame s) : ℤ) - decodeNat (afterFrame s)) *
      ((decodeNat (firstFrame s) : ℤ) - decodeNat (afterFrame s))) ≤
      (decodeNat (firstFrame s) : ℤ) * decodeNat (firstFrame s) +
        (decodeNat (afterFrame s) : ℤ) * decodeNat (afterFrame s)) := by
  have ha := PolySigned.ofNat polyFirstFrame
  have hb := PolySigned.ofNat polyAfterFrame
  exact ((ha.sub hb).mul (ha.sub hb)).le ((ha.mul ha).add (hb.mul hb))

end Cslib.Complexity.PolynomialEncoding.FrameLoop
