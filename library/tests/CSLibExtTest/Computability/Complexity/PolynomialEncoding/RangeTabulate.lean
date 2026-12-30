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
3. `collect` on an empty range and on three increasing `unary` indices with the same input,
   and a polynomial-time check using `polyCollect`.
4. `readGraph` on the empty graph and the two-edge graph above: the framed count and `rawEdges`
   list of framed `edgePayload` values via `read_encodeE`, and a time check using `polyReadGraph`.
5. `anyF sameEdge` via `hasEdge`: a present reverse edge and a pair absent in both directions.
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

open UnaryFrame

-- The body sees the increasing index first and the unchanged context second.
example : IsPolyTime (fun s => collect firstFrame (afterFrame s).length s) :=
  polyCollect polyAfterFrame polyFirstFrame

example : collect firstFrame 0 [true] = [] := rfl

example : collect (fun x => firstFrame x ++ afterFrame x) 3 [true] =
    [true, false, true, false, false, true] := by
  simp [collect, List.range_succ, unary]

example : IsPolyTime readGraph := polyReadGraph

example : readGraph (encodeE 0 []) = [false] := by rw [read_encodeE]; rfl

example : readGraph (encodeE 3 [(0, 1), (2, 0)]) =
    delimit (unary 3) ++ (delimit (edgePayload (0, 1)) ++ delimit (edgePayload (2, 0))) := by
  rw [read_encodeE]
  simp [rawEdges]

-- Unlike directed membership above, the framed test also accepts the reverse edge.
example : anyF sameEdge (delimit (unary 1) ++ unary 0) (rawEdges [(0, 1), (2, 0)]) = true := by
  rw [hasEdge]; decide

example : anyF sameEdge (delimit (unary 2) ++ unary 1) (rawEdges [(0, 1), (2, 0)]) = false := by
  rw [hasEdge]; decide

end Cslib.Complexity.PolynomialEncoding.FrameLoop
