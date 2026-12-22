/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.RawArith

/-!
Regression tests for `FlipDistancePointSetTriangulation.Internal.RawArith`: binary addition and
multiplication (including zero and noncanonical inputs), suffix iteration and last-frame extraction
on empty, valid and malformed frame sequences, and exact coordinate equality, orientation and
proper-crossing predicates on signed integer coordinates.
-/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.RawArith

namespace FlipDistanceRawArithTest

-- Addition and multiplication on canonical and noncanonical binary natural payloads.
example : addRaw [] [] = [] := by decide
example : decodeNat (addRaw (encodeNat 13) (encodeNat 29)) = 42 := by decide
example : decodeNat (addRaw [false] [false, false]) = 6 := by decide
example : mulRaw [] (encodeNat 17) = [] ∧ mulRaw (encodeNat 17) [] = [] := by decide
example : decodeNat (mulRaw (encodeNat 13) (encodeNat 19)) = 247 := by decide
example : decodeNat (mulRaw [false] [false, false]) = 8 := by decide

-- Suffix iteration and last-frame extraction on empty, valid and malformed frame sequences.
private def frames3 : List Bool :=
  delimit (encodeNat 1) ++ delimit (encodeNat 3) ++ delimit (encodeNat 5)

example : allSuffixes (fun _ _ _ => false) [] [] = true := by decide
example : allSuffixes (fun _ _ _ => true) [] [true] = false := by decide
example :
    allSuffixes (fun _ x r => r.isEmpty || decide (decodeNat x < decodeNat (firstFrame r)))
      [] frames3 = true := by decide
example :
    allSuffixes (fun _ x r => r.isEmpty || decide (decodeNat (firstFrame r) < decodeNat x))
      [] frames3 = false := by decide
-- A suffix predicate that rejects the empty remainder fails on nonempty lists, confirming the
-- final frame is checked with `r = []` rather than skipped.
example : allSuffixes (fun _ _ r => !r.isEmpty) [] frames3 = false := by decide
example : allSuffixes (fun _ _ r => !r.isEmpty) [] (delimit (encodeNat 1)) = false := by decide
example : allSuffixes (fun _ _ r => !r.isEmpty) [] [] = true := by decide
-- A valid first frame followed by a truncated tail is rejected by `allSuffixes` and yields `[]`
-- from `lastFrame`.
private def validThenTruncated : List Bool := delimit (encodeNat 1) ++ [true]
example : allSuffixes (fun _ _ _ => true) [] validThenTruncated = false := by decide
example : lastFrame validThenTruncated = [] := by decide

example : lastFrame [] = [] := by decide
example : lastFrame [true] = [] := by decide
example : lastFrame (delimit [true, false]) = [true, false] := by decide
example : lastFrame frames3 = encodeNat 5 := by decide
-- A valid nonempty list whose final frame has empty payload (`encodeNat 0 = []`) also yields
-- `lastFrame = []`, showing that a `[]` result cannot itself certify validity or nonemptiness.
private def framesLastEmpty : List Bool := delimit (encodeNat 1) ++ delimit []
example : bitDecode (α := List ℕ) framesLastEmpty = some [1, 0] ∧
    lastFrame framesLastEmpty = [] := by decide

-- Coordinate equality across distinct `(p, q)` encodings of the same signed integer point.
private def encPt (p q r s : ℕ) : List Bool :=
  bitEncode (((p, q), (r, s)) : (ℕ × ℕ) × (ℕ × ℕ))

example : coordEqRaw (encPt 5 2 0 3) (encPt 3 0 2 5) = true := by decide
example : coordEqRaw (encPt 5 2 0 3) (encPt 4 2 0 3) = false := by decide
-- `coordEqRaw` is not a validity check: empty inputs compare equal despite failing to decode.
example : bitDecode (α := (ℕ × ℕ) × (ℕ × ℕ)) [] = none ∧ coordEqRaw [] [] = true := by decide
-- A truncated frame is read as its partial payload rather than `[]`, so two invalid inputs can
-- also compare unequal.
example : firstFrame [true, true] = [true] ∧
    bitDecode (α := (ℕ × ℕ) × (ℕ × ℕ)) [true, true, true, true] = none ∧
    coordEqRaw [true, true, true, true] [] = false := by decide

-- Orientation sign on CCW, CW and collinear triples (including negative coordinates).
private def ptO : List Bool := encPt 0 0 0 0
private def ptX : List Bool := encPt 2 0 0 0
private def ptY : List Bool := encPt 0 0 3 0
private def ptNeg : List Bool := encPt 0 2 0 3
private def ptMid : List Bool := encPt 1 0 0 0

example : orientPosRaw ptO ptX ptY = true ∧ orientNegRaw ptO ptX ptY = false ∧
    orientZeroRaw ptO ptX ptY = false := by decide
example : orientNegRaw ptO ptY ptX = true ∧ orientPosRaw ptO ptY ptX = false := by decide
example : orientZeroRaw ptO ptMid ptX = true ∧ orientZeroRaw ptO ptO ptY = true := by decide
example : orientPosRaw ptNeg ptX ptY = true := by decide

-- Proper segment crossing vs. disjoint, shared-endpoint and T-junction segments.
private def pA : List Bool := encPt 0 1 0 1
private def pB : List Bool := encPt 1 0 1 0
private def pC : List Bool := encPt 0 1 1 0
private def pD : List Bool := encPt 1 0 0 1
private def pE : List Bool := encPt 0 0 2 0

example : crossesRaw pA pB pC pD = true := by decide
example : crossesRaw pA pC pB pD = false := by decide
-- Shared endpoint does not count as a proper crossing.
example : crossesRaw pA pB pA pC = false := by decide
-- Endpoint lying on the other segment (T-junction) does not count as a proper crossing.
example : crossesRaw ptO ptX ptMid pE = false := by decide

-- Polynomial-time combinator signatures.
example : IsPolyTime (List.reverse : List Bool → List Bool) := polyReverse
example : IsPolyTime fun s : List Bool => addRaw (firstFrame s) (afterFrame s) :=
  polyAdd polyFirstFrame polyAfterFrame
example : IsPolyTime fun s : List Bool => mulRaw (firstFrame s) (afterFrame s) :=
  polyMul polyFirstFrame polyAfterFrame
example : IsPolyTime lastFrame := polyLastFrame
example : IsPolyTime fun s : List Bool => coordEqRaw (firstFrame s) (afterFrame s) :=
  polyCoordEq polyFirstFrame polyAfterFrame
example : IsPolyTime fun s : List Bool =>
    crossesRaw (firstFrame s) (afterFrame s) (firstFrame s) (afterFrame s) :=
  polyCrosses polyFirstFrame polyAfterFrame polyFirstFrame polyAfterFrame

end FlipDistanceRawArithTest
