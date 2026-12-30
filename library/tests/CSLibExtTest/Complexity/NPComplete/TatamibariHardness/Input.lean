/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Input

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

-- Both lengths are zero, followed by the frame for a single true bit.
example : frameMatrix [false, false, true] = [false, false, true, true, false] := by
  decide

-- An empty run and a length-two run precede the bits false, true.
example : matrixBit [false, true, true, false, false, true] 1 = true :=
  matrixBit_eq 0 2 [false, true] 1 (by decide)

example : matrixBit [] 0 = false := by decide
