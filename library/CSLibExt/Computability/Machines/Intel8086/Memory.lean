/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.Intel8086.State

/-!
# Word-memory readback and frames

A little-endian store reads back its original 16-bit word, including physical bus wrap.
Only the two written byte addresses change. Nonoverlapping word reads are preserved.
Offset translation is injective within every fixed segment, including physical bus wrap.
Segmented word stores read back their value even when the 16-bit offset wraps.

Original formalization by jcguu95.
-/
@[expose] public section

namespace Cslib.Machines.Intel8086

/-- Consecutive byte addresses remain distinct even at physical bus wrap. -/
theorem address_next_ne (a : Address) : a ≠ a + 1 := by
  intro same
  have equality := congrArg BitVec.toNat same
  simp at equality
  omega

/-- Reading at the store address recovers the original word. -/
theorem write16_at (m : Memory) (a : Address) (v : Word) :
    read16 (write16 m a v) a = v := by
  apply BitVec.eq_of_toNat_eq
  simp [read16, write16, storeByte]
  omega

/-- Every byte outside the two store addresses is preserved. -/
theorem write16_frame {m : Memory} {a p : Address} {v : Word}
    (first : p ≠ a) (second : p ≠ a + 1) : (write16 m a v) p = m p := by
  simp only [write16, storeByte, ite_eq_right second, ite_eq_right first]

/-- If `p ≠ a`, `p ≠ a + 1` and `p + 1 ≠ a`, reading a word at `p` after
writing a word at `a` preserves its value. Addition wraps on the 20-bit physical bus. -/
theorem read16_frame {m : Memory} {a p : Address} {v : Word}
    (first : p ≠ a) (second : p ≠ a + 1) (third : p + 1 ≠ a) :
    read16 (write16 m a v) p = read16 m p := by
  have fourth : p + 1 ≠ a + 1 := by
    intro same
    apply first
    apply BitVec.eq_of_toNat_eq
    have equality := congrArg BitVec.toNat same
    have pBound := p.isLt
    have aBound := a.isLt
    simp only [BitVec.toNat_add] at equality
    omega
  unfold read16
  rw [write16_frame first second, write16_frame third fourth]

/-- In segment `0x07C0`, offset `offset` translates to physical address
`31744 + offset.toNat`, with no 20-bit wrap. -/
theorem physical_boot_toNat (offset : Word) :
    (physical 0x07c0 offset).toNat = 31744 + offset.toNat := by
  simp [physical]
  omega

/-- Distinct 16-bit offsets in any fixed segment translate to distinct physical addresses. -/
theorem physical_injective (segment : Word) : Function.Injective (physical segment) := by
  intro a b same
  apply BitVec.eq_of_toNat_eq
  have equality := congrArg BitVec.toNat same
  simp [physical] at equality
  omega

/-- Distinct offsets in segment `0x07C0` translate to distinct physical addresses. -/
theorem physical_boot_injective {a b : Word} (same : physical 0x07c0 a = physical 0x07c0 b) :
    a = b := by
  exact physical_injective 0x07c0 same

/-- A segmented word store reads back its original value, including 16-bit offset wrap. -/
theorem loadWord_storeWord (st : State) (segment : Segment) (offset value : Word) :
    loadWord (storeWord st segment offset value) segment offset = value := by
  have different : physical (st.segments segment) offset ≠
      physical (st.segments segment) (offset + 1) := by
    intro same
    have equality := congrArg BitVec.toNat (physical_injective (st.segments segment) same)
    simp at equality
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [loadWord, storeWord, setMemory, storeByte]
  rw [ite_eq_right different]
  simp
  omega

/-- A segmented word store preserves every byte outside its two physical addresses. -/
theorem storeWord_frame (st : State) (segment : Segment) (offset value : Word) (p : Address)
    (first : p ≠ physical (st.segments segment) offset)
    (second : p ≠ physical (st.segments segment) (offset + 1)) :
    (storeWord st segment offset value).memory p = st.memory p := by
  simp only [storeWord, setMemory, storeByte, ite_eq_right second, ite_eq_right first]

end Cslib.Machines.Intel8086
