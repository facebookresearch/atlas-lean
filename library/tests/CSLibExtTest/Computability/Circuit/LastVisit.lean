/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.LastVisit
meta import CSLibExt.Computability.Circuit.LastVisit

/-! # Revisited writes, skipped times, fresh cells and flattened NAND wiring -/

open Cslib.Circuit.LastVisit
private def swap : Block 1 1 4 where
  initial _ := false
  operand i _ := if i = 0 then .inl .input else if i = 1 then .inr 0
                 else if i = 2 then .inl (.tape 0) else .inr 2
  stateOut _ := 3
  writeOut _ := 1
private def pos (_ : Fin 1) (t : ℕ) := t % 2
#guard previous (pos 0) 1 4 == (some 3,1)
#guard previous (pos 0) 0 4 == (some 2,2)
#guard previous (pos 0) 2 4 == (none,4)
#guard !(circuitOutput swap id pos [true,false,false,true] 2 0)
#guard circuitOutput swap id pos [true,false,false,true] 3 0
#guard !(circuitOutput swap id pos [true,false,false,true] 5 0)
#guard physicalOutput swap id pos [true,false,false,true] 3 0
-- Two constants, four inputs, four gates per block. The tape-read gate at t=2 points
-- to the *write* gate (slot 1) at t=0, not to the previous tick or the previous read gate.
#guard address swap id pos 4 4 (6+2*4+2) false == some 7
#guard address swap id pos 4 4 (6+2) true == some 0
#guard address swap id pos 4 4 22 true == none
