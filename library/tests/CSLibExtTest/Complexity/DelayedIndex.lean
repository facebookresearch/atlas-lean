/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.DelayedIndex
meta import CSLibExt.Complexity.DelayedIndex

/-! # Deadline halts, short failures, least candidates, and a payload containing zero -/
open Cslib.Complexity.DelayedIndex
private def always (b : Bool) : Program := ⟨1,0,fun _ _ => .inl b⟩
private def machineAt (i : ℕ) := always (i == 0)
private def oneStep : Program := ⟨2,0,fun q s => if q = 0 then .inr (1,s,true) else .inl true⟩
#guard candidate (fun _ => oneStep) 0 [true] == none
#guard candidate (fun _ => oneStep) 1 [true] == some true
#guard index machineAt (fun _ => false) 0 == 0
#guard index machineAt (fun _ => false) 16 == 1
#guard index (fun _ => always false) satBase 8 == 0
#guard index (fun _ => always false) satBase 16 == 2
#guard formulaValue [true,false] [true] == some true
#guard formulaValue [false,false] [] == none
#guard !(satBase [false,true])
#guard padded (fun _ => always false) satBase [true,false,false,true]
#guard !(padded (fun _ => always false) satBase [true,false,false,true,true])
#guard !(padded (fun _ => always true) satBase [true,true,true])
