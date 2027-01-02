/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.SuccessorHeadReset
public meta import CSLibExt.Computability.Machines.SuccessorHeadReset
import MathlibExt.Data.Nat.BitEncodingLaws

open HeadSuccessor
#guard run 8 ⟨.seek,[],[true,true,true]⟩ == ⟨.done,[],[true,false,false,false]⟩
#guard run 8 ⟨.seek,[],[true,false,true]⟩ == ⟨.done,[],[true,true,false]⟩
#guard run 2 ⟨.seek,[],[]⟩ == ⟨.done,[],[true]⟩
#guard run 6 ⟨.seek,[],[false,false]⟩ == ⟨.done,[],[false,true]⟩
#guard tick ⟨.carry,[true,false],[false]⟩ == ⟨.carry,[false],[false,false]⟩
#guard tick ⟨.done,[],[true]⟩ == ⟨.done,[],[true]⟩

-- The machine statement at an overflowing row and at a carry with a nonempty prefix.
example : ∃ out, machine.OutputsWithinTime [true, true] out 6 ∧ Nat.ofBitsBE out = 4 := by
  simpa [Nat.ofBitsBE_cons, show Nat.ofBitsBE [] = 0 from rfl] using
    machine_outputsWithinTime [true, true]
example : ∃ out, machine.OutputsWithinTime [true, false, true] out 8 ∧ Nat.ofBitsBE out = 6 := by
  simpa [Nat.ofBitsBE_cons, show Nat.ofBitsBE [] = 0 from rfl] using
    machine_outputsWithinTime [true, false, true]
