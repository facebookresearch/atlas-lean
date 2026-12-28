/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import MathlibExt.Computability.TuringMachine.Composition

/-! Regression tests for the list checks: the count-up check with a wrong start, step or end and on
the empty list, the check of consecutive entries on the empty list and on the last entry, the same
checks on raw bit strings with a noncanonical frame, a missing terminator and an empty list, and the
polynomial-time statements on composed arguments. -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.ListChecks

-- `0, 1, 2` counts up to `3`; a wrong start, step or end, or the empty list, does not.
example : isRange [0, 1, 2] 3 = true ∧ isRange [] 0 = false ∧ isRange [1, 2] 3 = false ∧
    isRange [0, 2] 3 = false ∧ isRange [0, 1] 3 = false := by
  simp only [isRange_def, chainTo_def]
  decide

-- The empty list fails the check of consecutive entries; the last entry is compared with the
-- entry that follows the list.
example : chainTo (fun a b => decide (a < b)) ([] : List ℕ) 0 = false ∧
    chainTo (fun a b => decide (a < b)) [1, 2] 3 = true ∧
    chainTo (fun a b => decide (a < b)) [1, 2] 2 = false := by
  simp only [chainTo_def]
  decide

-- The encodings of `0, 1, 2` count up to the encoding of `3`, and not to that of `4`.
example : isRangeRaw (bitEncode [0, 1, 2]) (bitEncode 3) = true ∧
    isRangeRaw (bitEncode [0, 1, 2]) (bitEncode 4) = false := by
  simp only [isRangeRaw_def, chainToRaw_def]
  decide

-- The payload `[false]` reads as `2`, and the noncanonical frame `[true, false]` as `5`, not `1`.
example : isRangeRaw (delimit [] ++ delimit [true]) [false] = true ∧
    isRangeRaw (delimit [] ++ delimit [true, false]) (bitEncode 2) = false := by
  simp only [isRangeRaw_def, chainToRaw_def]
  decide

-- The empty list, and a frame missing its terminator, fail both raw checks.
example : isRangeRaw [] [] = false ∧ isRangeRaw [true, true] (bitEncode 1) = false ∧
    chainToRaw (fun _ _ _ => true) [] [] [] = false ∧
    chainToRaw (fun _ _ _ => true) [] [true, false, true] [] = false := by
  simp only [isRangeRaw_def, chainToRaw_def]
  decide

-- The raw check of consecutive frames compares the last frame with the frame that follows.
example : chainToRaw (fun _ a b => decide (a.length < b.length)) [] (delimit [] ++ delimit [true])
      [true, true] = true ∧
    chainToRaw (fun _ a b => decide (a.length < b.length)) [] (delimit [] ++ delimit [true])
      [true] = false := by
  simp only [chainToRaw_def]
  decide

example : IsPolyTime fun s : List Bool => isRangeRaw (firstFrame s) (afterFrame s) :=
  polyIsRangeRaw polyFirstFrame polyAfterFrame

example : IsPolyTime fun s : List Bool =>
    chainToRaw (fun _ a b => decide (decodeNat a < decodeNat b)) (firstFrame s) (firstFrame s)
      (afterFrame s) :=
  polyChainToRaw (polyNatLt (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) polyFirstFrame polyFirstFrame polyAfterFrame
