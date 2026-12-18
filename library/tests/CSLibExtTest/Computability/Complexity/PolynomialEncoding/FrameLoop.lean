/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-! Regression tests for the frame loops: a list with an empty frame, an index past the last
frame, a noncanonical binary index, a frame missing its terminator, the zero test for binary
payloads, and the polynomial-time statements on composed arguments. -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- The frames `[true]`, `[false, true]` and `[]`.
private def xs : List Bool := delimit [true] ++ delimit [false, true] ++ delimit []

example : firstFrame xs = [true] ∧ afterFrame xs = delimit [false, true] ++ delimit [] := by
  decide

-- An incomplete first frame has nothing after it.
example : afterFrame [true, true, true] = [] := by decide

example : frameAt (encodeNat 1) xs = [false, true] := by decide

-- An index past the last frame gives the empty payload.
example : frameAt (encodeNat 7) xs = [] ∧ frameLt (encodeNat 3) xs = false := by decide

-- The payload `[false]` reads as `2`, with an implicit leading one.
example : frameAt [false] xs = [] ∧ frameLt [false] xs = true := by decide

example : frameCountEq (encodeNat 3) xs = true ∧ frameCountEq (encodeNat 2) xs = false := by
  decide

example : frameSub (encodeNat 5) xs = encodeNat 2 ∧ frameSub (encodeNat 2) xs = [] := by
  decide

-- Noncanonical payload `[false]` (value 2) minus 1 frame gives `1`; malformed framing gives `[]`.
example : frameSub [false] (delimit []) = encodeNat 1 ∧ frameSub (encodeNat 5) [true] = [] := by
  decide

example : allF (fun _ x => !x.isEmpty) [] xs = false ∧ anyF (fun _ x => x == [true]) [] xs :=
  by decide

-- Lists of different lengths fail the lockstep check.
example : all2 (fun _ _ _ => true) [] xs (delimit [] ++ delimit []) = false := by decide

-- A frame missing its terminator fails every check.
example : allF (fun _ _ => true) [] [true, false] = false := by decide

example : anyF (fun _ _ => true) [] [true] = false := by decide

example : decide (decodeNat [false] < decodeNat [true, true]) = true := by decide

-- A noncanonical nonempty payload is not `0`.
example : decodeNat [false, false] ≠ 0 := by simp [decodeNat_eq_zero_iff]

example : IsPolyTime fun s : List Bool =>
    decide (decodeNat (afterFrame s) < decodeNat (firstFrame s)) :=
  polyNatLt polyAfterFrame polyFirstFrame

example : IsPolyTime fun s : List Bool => frameAt (firstFrame s) (afterFrame s) :=
  polyFrameAt polyFirstFrame polyAfterFrame

example : IsPolyTime fun s : List Bool => frameSub (firstFrame s) (afterFrame s) :=
  polyFrameSub polyFirstFrame polyAfterFrame
