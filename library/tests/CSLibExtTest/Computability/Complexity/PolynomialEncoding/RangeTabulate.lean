/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.RangeTabulate
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Tests for `PolynomialEncoding.RangeTabulate`

Tests in this file:
1. Polynomial-time combinator checks for `polyZeros`, `polyUnaryMul`, `polyGrid`, and
   `polyUnaryEdgePresent`.
2. `unaryEdgePresent` on a small graph (`encodeE 3 [(0, 1), (2, 0)]`): present directed edge,
   absent reverse edge, absent self-loop, and empty graph (`encodeE 0 []`).
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding ComplexityTheory

example : IsPolyTime (fun s : List Bool => List.replicate (firstFrame s).length false) :=
  polyZeros polyFirstFrame

example : IsPolyTime (fun s : List Bool =>
    List.replicate ((firstFrame s).length * (afterFrame s).length) false) :=
  polyUnaryMul polyFirstFrame polyAfterFrame

example : IsPolyTime (fun s : List Bool =>
    (List.range (firstFrame s).length).flatMap fun i =>
      (List.range (afterFrame s).length).flatMap fun j => bitEncode (i + j)) := by
  refine polyGrid polyFirstFrame polyAfterFrame (f := fun _ i j => bitEncode (i + j)) ?_
  intro _ hi hj _ hhi hhj
  simpa [Function.comp_def, BinaryNatEncoding.bitEncode_nat] using
    (StreamScan.polyAppend hhi hhj).comp polyLength

example : IsPolyTime (fun s : List Bool =>
    unaryEdgePresent (firstFrame s) (firstFrame (afterFrame s)).length
      (afterFrame (afterFrame s)).length) :=
  polyUnaryEdgePresent polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)

example : unaryEdgePresent (encodeE 3 [(0, 1), (2, 0)]) 0 1 = true := by
  rw [unaryEdgePresent_encode]; decide

example : unaryEdgePresent (encodeE 3 [(0, 1), (2, 0)]) 1 0 = false := by
  rw [unaryEdgePresent_encode]; decide

example : unaryEdgePresent (encodeE 3 [(0, 1), (2, 0)]) 0 0 = false := by
  rw [unaryEdgePresent_encode]; decide

example : unaryEdgePresent (encodeE 0 []) 0 0 = false := by
  rw [unaryEdgePresent_encode]; decide

end Cslib.Complexity.PolynomialEncoding.FrameLoop
