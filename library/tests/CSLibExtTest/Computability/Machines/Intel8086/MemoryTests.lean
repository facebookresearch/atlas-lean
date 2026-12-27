/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.Intel8086.Memory

/-! Kernel-checked little-endian transfers, physical and segment-offset wrap, and state frames. -/

open Cslib.Machines.Intel8086

namespace Cslib.Machines.Intel8086.Tests

private def emptyMemory : Memory := fun _ => 0

private def emptyState : State where
  regs := fun _ => 0
  segments := fun _ => 0
  ip := 0
  flags := ⟨false, false, false, false, false, false, false, false, false⟩
  memory := emptyMemory

private def boundaryState : State :=
  {emptyState with memory := fun a =>
    if a = 0xffff then 0x33 else if a = 0x10000 then 0x22 else if a = 0 then 0x11 else 0}

-- At offset 0xFFFF, the high byte is at offset zero of the same segment.
example : loadWord boundaryState .ds 0xffff = 0x1133 := by decide
example : (storeWord boundaryState .ss 0xffff 0xabcd).memory 0xffff = 0xcd := by decide
example : (storeWord boundaryState .ss 0xffff 0xabcd).memory 0 = 0xab := by decide
example : (storeWord boundaryState .ss 0xffff 0xabcd).memory 0x10000 = 0x22 := by decide
example : loadWord (storeWord boundaryState .ss 0xffff 0xabcd) .ss 0xffff = 0xabcd := by
  decide

-- Nonzero segments wrap the offset to their own base, not physical address zero.
private def shiftedState : State := {emptyState with segments := fun _ => 0x1000}
example : (storeWord shiftedState .ds 0xffff 0xabcd).memory 0x10000 = 0xab := by decide
example : (storeWord shiftedState .ds 0xffff 0xabcd).memory 0x20000 = 0 := by decide
example (st : State) (s : Segment) (o v : Word) : loadWord (storeWord st s o v) s o = v :=
  loadWord_storeWord st s o v

-- Apply the frame theorem at a nonzero segment and a wrapping word offset.
-- This holds for arbitrary memory, register values and stored word.
example (st : State) (value : Word) (segment : st.segments .ds = 0x1000) :
    (storeWord st .ds 0xffff value).memory 0x20000 = st.memory 0x20000 := by
  apply storeWord_frame
  · rw [segment]
    decide
  · rw [segment]
    decide

-- Ordinary readback and the little-endian byte order.
example : read16 (write16 emptyMemory 0x100 0x1234) 0x100 = 0x1234 := by decide
example : (write16 emptyMemory 0x100 0x1234) 0x100 = 0x34 := by decide
example : (write16 emptyMemory 0x100 0x1234) 0x101 = 0x12 := by decide
example : (write16 emptyMemory 0x100 0x1234) 0x102 = 0 := by decide

-- The second physical byte wraps to address zero on the modeled 20-bit bus.
example : (write16 emptyMemory 0xfffff 0xabcd) 0xfffff = 0xcd := by decide
example : (write16 emptyMemory 0xfffff 0xabcd) 0 = 0xab := by decide
example : read16 (write16 emptyMemory 0xfffff 0xabcd) 0xfffff = 0xabcd := by decide

-- Segment aliasing is intentional; a segment/offset pair is not a unique address.
example : physical 0x1000 0x10 = physical 0x1001 0 := by decide
example : physical 0xffff 0x10 = 0 := by decide
example : (physical 0x07c0 0xffff).toNat = 97279 := by decide

example (m : Memory) (a : Address) (v : Word) : read16 (write16 m a v) a = v :=
  write16_at m a v
example (m : Memory) (v : Word) : (write16 m 0x100 v) 0x102 = m 0x102 :=
  write16_frame (by decide) (by decide)
example (st : State) (v : Word) : (setReg st .ax v).regs .cx = st.regs .cx :=
  setReg_other st .ax .cx v (by decide)
example (st : State) (v : Word) : (storeWord st .ds 0x100 v).flags = st.flags := rfl

#print axioms write16_at
#print axioms write16_frame
#print axioms read16_frame
#print axioms physical_boot_injective
#print axioms physical_injective
#print axioms loadWord_storeWord
#print axioms setReg_same
#print axioms setReg_other

end Cslib.Machines.Intel8086.Tests
