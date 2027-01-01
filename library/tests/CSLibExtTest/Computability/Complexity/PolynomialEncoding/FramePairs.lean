/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FramePairs
import MathlibExt.Computability.TuringMachine.Composition

/-! Regression tests for the check on every pair of frames: distinct and repeated payloads, the
empty list and a single frame, the order in which a pair is checked, a frame missing its
terminator, a noncanonical payload and the canonical payload of `5`, the check on a decoded list and
the polynomial-time statement on composed arguments. -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.FramePairs

-- The frames `[true]`, `[false, true]` and `[]`.
private def xs : List Bool := delimit [true] ++ delimit [false, true] ++ delimit []

example : pairsF (fun _ a b => a != b) [] xs = true := by decide

-- A repeated payload fails.
example : pairsF (fun _ a b => a != b) [] (xs ++ delimit [true]) = false := by decide

-- No pair to check in the empty list or in a single frame.
example : pairsF (fun _ _ _ => false) [] [] = true ∧
    pairsF (fun _ _ _ => false) [] (delimit [true]) = true := by
  decide

-- A pair is checked with its earlier frame first.
example : pairsF (fun _ a b => decide (a.length < b.length)) [] (delimit [] ++ delimit [true]) ∧
    pairsF (fun _ a b => decide (a.length < b.length)) [] (delimit [true] ++ delimit []) = false :=
  by decide

-- A frame missing its terminator fails the check.
example : pairsF (fun _ _ _ => true) [] [true, false, true] = false := by decide

-- `[true, false]` and `[true, false, true]` both read as `5`: distinct as bit strings, equal as
-- binary naturals.
example : pairsF (fun _ a b => a != b) [] (delimit [true, false] ++ delimit [true, false, true]) ∧
    pairsF (fun _ a b => !decide (decodeNat a = decodeNat b)) []
      (delimit [true, false] ++ delimit [true, false, true]) = false := by
  decide

example : [1, 2, 3].Pairwise fun a b : ℕ => decide (a < b) = true :=
  (pairsB_eq_true _ _).mp (by decide)

-- On the encoding of a list of naturals, the check reads the decoded entries.
example : pairsF (fun _ a b => !decide (decodeNat a = decodeNat b)) [] (bitEncode [1, 2, 3]) =
    true := by
  rw [pairsF_decode (R := fun a b : ℕ => !decide (a = b)) (bitDecode_bitEncode _)
    fun y z a b hy hz => by rw [Option.some.inj hy, Option.some.inj hz]]
  decide

example : IsPolyTime fun s : List Bool =>
    pairsF (fun _ a b => !decide (decodeNat a = decodeNat b)) (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyPairsF (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))) hF hA
