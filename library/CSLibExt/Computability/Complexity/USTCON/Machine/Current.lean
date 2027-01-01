/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Compare
public import CSLibExt.Computability.Complexity.USTCON.Machine.ParsePrefix
import Mathlib.Tactic

/-! # Interpreting the walker's slot and comparison registers

A span and a stride tag represent the current vertex without storing its label. Given a stable
parsed layout and this representation, the target test accepts numerical equality, even for
distinct encodings; otherwise it preserves the slot and changes only comparison scratch.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan Cslib.Complexity.FOTC.Internal

variable {x : List Bool}

/-- **Stable input layout.** These registers, written during parsing, are read-only during
the walk. The input head is parked at the first bit at each high-level boundary. -/
structure Stable (s : Frame 48 x) : Prop where
  /-- The scanner constants and head position are valid. -/
  cs : Constants s
  /-- Number of input bits. -/
  len : s.reg 3 = x.length
  /-- Number of listed edges. -/
  count : s.reg 4 = edgeCount x
  /-- Vertex-count numeral. -/
  n : HasSpan s 9 10 (vertexCountSpan x)
  /-- Edge-list payload. -/
  edges : HasSpan s 11 12 (edgesSpan x)
  /-- Source numeral. -/
  src : HasSpan s 13 14 (sourceSpan x)
  /-- Target numeral. -/
  dst : HasSpan s 15 16 (targetSpan x)

/-- **Stable register set.** The constants, length, edge count and four stored input fields. -/
def staticRegs : Finset Reg := {0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16}

/-- **Stable layout under scratch writes.** Preserving these registers and the input head
preserves the layout independently of the logical coin cursor. -/
theorem Stable.of_agree {s u : Frame 48 x} (h : Stable s) (hp : u.pos = s.pos)
    (eq : ∀ i ∈ staticRegs, u.reg i = s.reg i) : Stable u := by
  constructor
  · exact ⟨(congrArg Fin.val hp).trans h.cs.1, (eq 0 (by decide)).trans h.cs.2.1,
      (eq 1 (by decide)).trans h.cs.2.2.1, (eq 2 (by decide)).trans h.cs.2.2.2⟩
  · exact (eq 3 (by decide)).trans h.len
  · exact (eq 4 (by decide)).trans h.count
  · exact ⟨(eq 9 (by decide)).trans h.n.1, (eq 10 (by decide)).trans h.n.2⟩
  · exact ⟨(eq 11 (by decide)).trans h.edges.1, (eq 12 (by decide)).trans h.edges.2⟩
  · exact ⟨(eq 13 (by decide)).trans h.src.1, (eq 14 (by decide)).trans h.src.2⟩
  · exact ⟨(eq 15 (by decide)).trans h.dst.1, (eq 16 (by decide)).trans h.dst.2⟩

/-- **Tag-dependent stride.** Zero names the original source, one a first endpoint, and
two a second endpoint; their strides are respectively two, eight and four. Other tags follow
the second-endpoint case in the machine table. -/
def tagStride (tag : ℕ) := if tag = 0 then 2 else if tag = 1 then 8 else 4

/-- **Current slot representation.** Registers 17 and 18 are the span bounds of the indicated
slot and register 19 chooses its physical stride. -/
def Current (s : Frame 48 x) (v : Slot) : Prop := HasSpan s 17 18 (slotSpan x v) ∧
  tagStride (s.reg 19) = (slotSpan x v).stride

/-- **Transport of the current slot.** Unchanged position and tag registers represent the
same slot after a machine block. -/
theorem Current.of_agree {s u : Frame 48 x} {v : Slot} (p : Current s v)
    (h₁ : u.reg 17 = s.reg 17) (h₂ : u.reg 18 = s.reg 18) (h₃ : u.reg 19 = s.reg 19) :
    Current u v := ⟨⟨h₁.trans p.1.1, h₂.trans p.1.2⟩, h₃ ▸ p.2⟩

/-- **Current-slot stride implementation.** The comparison's tagged advance block implements
the current tag's stride while the scanner constants remain correct. -/
theorem advances_current (r : ℕ → Bool) (F tag : ℕ) :
    Advances r F (tagStride tag) tag advanceCurrent x := by
  intro s i z o t cap
  by_cases a : tag = 0
  · simp only [tagStride, a, ite_true] at cap ⊢
    simp only [advanceCurrent, Code.eval, eqR, tick, z, o, t, a, ite_true, thenExit]
    exact eval_bump r F s i 2 cap
  · by_cases b : tag = 1
    · simp only [tagStride, b, ite_true] at cap ⊢
      simp only [advanceCurrent, Code.eval, eqR, tick, z, o, t, b, ite_true, thenExit]
      exact eval_bump r F s i 8 cap
    · simp only [tagStride, a, b, ite_false] at cap ⊢
      simp only [advanceCurrent, Code.eval, eqR, tick, z, o, t, a, b, ite_false, thenExit,
        Bool.false_eq_true]
      exact eval_bump r F s i 4 cap

/-- **Current-target test.** If the encoded labels agree, the machine emits true. Otherwise
it continues with the same slot and all registers outside comparison scratch unchanged. -/
theorem eval_checkTarget (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (v : Slot) (p : Current s v)
    (st : Stable s) (hf : x.length + 3 ≤ F) :
    if fieldEq x (slotSpan x v) (targetSpan x) then checkTarget.eval r F s = some (.error true)
    else ∃ u, checkTarget.eval r F s = some (.ok u) ∧ Preserves s u cmpScratch := by
  have ad := advances_current (x := x) r F (s.reg 19)
  rw [p.2] at ad
  have atgt := advances_bump (x := x) r F 1 (s.reg 19)
  rw [← stride_targetSpan x] at atgt
  obtain ⟨u, ev, keep, val⟩ := eval_compareSpans r s _ _ (fits_slotSpan x v) (fits_targetSpan x)
    17 18 15 16 advanceCurrent (bump 1) ad (by simpa [stride_targetSpan] using atgt) (by decide)
    (by decide) (by decide) st.cs p.1 st.dst hf
  have z := (keep.2.2 0 (by decide)).trans st.cs.2.1
  cases he : fieldEq x (slotSpan x v) (targetSpan x) with
  | false =>
    have ne : fieldVal x (slotSpan x v) ≠ fieldVal x (targetSpan x) := fun h =>
      Bool.noConfusion (he.symm.trans ((fieldEq_iff ..).mpr h))
    have neq : u.reg 35 ≠ 0 := by rw [val]; simp only [cmpCode, ne, ite_false]; split <;> decide
    refine ⟨u, ?_, keep⟩
    simp [checkTarget, series, Code.eval_seq, ev, thenExit, Code.eval, eqR, tick, z, neq, nop,
      inputTapeAt]
    split <;> rfl
  | true =>
    have eq := (fieldEq_iff ..).mp he
    have eq' : u.reg 35 = 0 := by simp [val, cmpCode, eq]
    simp [checkTarget, series, Code.eval_seq, ev, thenExit, Code.eval, eqR, tick, z, eq', stop]

end Cslib.Complexity.USTCON.Machine.Blocks
