/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.RatNormalize

/-! Regression tests for the reduction of encoded rationals to lowest terms. -/

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.RatNormalize
open Cslib.Complexity.Classes (RatEnc toRat)
open Cslib.Complexity.Classes.QuantumGates (ratEncOfRat)

-- `-6/4` reduces to `-3/2`.
example : ratEncReduce (true, 6, 4) = (true, 3, 2) := by decide
-- A negative zero loses its sign, and a zero denominator reads as `0/1`.
example : ratEncReduce (true, 0, 5) = (false, 0, 1) := by decide
example : ratEncReduce (true, 3, 0) = (false, 0, 1) := by decide
-- Already reduced encodings are unchanged.
example : ratEncReduce (false, 7, 9) = (false, 7, 9) := by decide

example : ratEncReduce (true, 6, 4) = ratEncOfRat (toRat (true, 6, 4)) := ratEncReduce_eq _
example (r : RatEnc) : (ratEncReduce r).2.1 = (toRat r).num.natAbs := ratEncReduce_num r
example (r : RatEnc) : (ratEncReduce r).2.2 = (toRat r).den := ratEncReduce_den r

example : IsPolyTime ratEncReduce := polyRaw_ratEncReduce.isPolyTime
