/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap

/-!
# Tests for finite-state scans inside frames

The tests run `frameMap` on one and two levels of frames, including an empty frame, and the
framing test and frame counter on complete, incomplete and empty inputs.
-/

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameMap

-- Negate every payload bit and close each payload with `true`.
private def negStep (_ : Unit) (b : Bool) : Unit × List Bool := ((), [!b])

example : frameMap negStep (fun _ => [true]) () (delimit [true, false] ++ delimit []) =
    delimit [false, true, true] ++ delimit [true] := by decide

example : frameMap (frameStep negStep (fun _ => []) ()) (fun _ => []) (false, ())
    (delimit (delimit [true] ++ delimit [false, false]) ++ delimit []) =
      delimit (delimit [false] ++ delimit [true, true]) ++ delimit [] := by decide

example : framesFlag (delimit [true] ++ delimit []) = [] := by decide
example : framesFlag [] = [] := by decide
example : framesFlag [true, false] = [false] := by decide
example : framesFlag [true] = [false] := by decide

example : frameMarks (delimit [true] ++ delimit [] ++ delimit [false, false]) =
    [true, true, true] := by decide
example : frameMarks [] = [] := by decide
