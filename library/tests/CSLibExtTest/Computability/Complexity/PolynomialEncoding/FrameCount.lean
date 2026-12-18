/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount

/-!
# Tests for the frame-multiplicity check

The tests evaluate `countCheck` in both directions on repeated, distinct, empty and incompletely
framed inputs, and run the machine to its answer on the same inputs.
-/

open Turing MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameCount

set_option maxRecDepth 20000

example : countCheck true (delimit [true] ++ delimit [false] ++ delimit [true] ++
    delimit [false]) [true, true] = true := by decide
example : countCheck true (delimit [true] ++ delimit [true] ++ delimit [false])
    [true, true] = false := by decide
example : countCheck false (delimit [true] ++ delimit [] ++ delimit [false])
    [true, true] = true := by decide
example : countCheck false (delimit [true] ++ delimit [true]) [true, true] = false := by decide
example : countCheck true [] [true] = true := by decide
example : countCheck true [true] [] = false := by decide

private def drive (dir : Bool) : ℕ → TM2.Cfg (fun _ : K => Bool) Lab Bool → Option Lab
  | 0, _ => none
  | n + 1, c =>
    if c.l = some .yes ∨ c.l = some .no then c.l
    else (TM2.step (prog dir) c).bind (drive dir n)

private def answer (dir : Bool) (x u : List Bool) : Option Lab :=
  drive dir (16 * (x.length + u.length + 1) ^ 2 + 1)
    ⟨some .cpF1, false, st x [] [] u [] [] [] [] [] []⟩

example : answer true (delimit [true] ++ delimit [true]) [true, true] = some .yes := by decide
example : answer true (delimit [true] ++ delimit [false]) [true, true] = some .no := by decide
example : answer false (delimit [true] ++ delimit [false]) [true, true] = some .yes := by decide
example : answer false (delimit [] ++ delimit []) [true, true] = some .no := by decide
example : answer true [true, true] [] = some .no := by decide
