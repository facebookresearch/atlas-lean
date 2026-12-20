/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ConfigurationMatrix
meta import CSLibExt.Complexity.ConfigurationMatrix

/-! # Direction, the extra sink, bit writes and overflow -/

open Cslib.Complexity.ConfigurationMatrix

private def demo : Machine 2 where
  start := 0
  accepts i := i == 1
  rule _ input _ b := if b then some (1,input.getD false,none,none)
                      else some (0,true,none,some true)
private def x (_ : Fin 1) := true
-- Two labels × two input positions × one work position × two cell values, then the sink.
#guard vertices 2 1 0 == 9
#guard ((endpoints demo 1 0).1.val,(endpoints demo 1 0).2.val) == (0,8)
#guard matrixBit demo x 0 5 == some true
#guard matrixBit demo x 0 (5*9) == some false
#guard matrixBit demo x 0 (5*9+8) == some true
#guard matrixBit demo x 0 (8*9+8) == some false
-- The branch moving right off the only cell is discarded, not clamped to update cell zero.
#guard matrixBit demo x 0 1 == some false
#guard readAddress demo x 0 [false,true,false,true] == some true
#guard readAddress demo x 0 (List.replicate 32 true) == none
