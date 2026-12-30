/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.ScanRules
import Mathlib.Tactic

/-! # Register writes, fixed strides and guards

A frame-preservation relation records the registers a block may write while fixing the head and
logical coin cursor. A fixed-stride advance adds its stride when the sum fits and otherwise
rejects on overflow from an in-range start; a guard continues or rejects according to its test.
-/

public section

namespace Cslib.Complexity.USTCON.Machine

open Cslib.Complexity.FOTC.Internal Blocks

variable {x : List Bool}

/-- **Registers preserved outside a scratch set.** Two boundary frames have the same input
position, logical cursor, and unsigned value of every register outside the specified set. -/
@[expose] def Preserves (s t : Frame 48 x) (touch : Finset Reg) : Prop :=
  t.pos = s.pos ∧ t.used = s.used ∧ ∀ a ∉ touch, t.reg a = s.reg a

/-- **Transitive frame preservation.** Two successive changes touch at most the union of the
two individual scratch sets. -/
theorem Preserves.trans {s t u : Frame 48 x} {a b : Finset Reg} (h : Preserves s t a)
    (k : Preserves t u b) : Preserves s u (a ∪ b) := by
  refine ⟨k.1.trans h.1, k.2.1.trans h.2.1, fun i hi => ?_⟩
  simp only [Finset.mem_union, not_or] at hi
  exact (k.2.2 _ hi.2).trans (h.2.2 _ hi.1)

/-- **Enlarging the set of possibly modified registers preserves the guarantee.** -/
theorem Preserves.mono {s t : Frame 48 x} {a b : Finset Reg} (h : Preserves s t a)
    (sub : a ⊆ b) : Preserves s t b := ⟨h.1, h.2.1, fun i hi => h.2.2 i (fun he => hi (sub he))⟩

private theorem put_same (s : Frame 48 x) (a : Reg) : s.put a (s.reg a) = s := by simp [Frame.put]

/-- **Fixed strides at instruction boundaries.** If the final offset is representable, a
block of $d$ increments adds $d$ without wrapping. It preserves all other registers, the
head position and the coin cursor. -/
theorem Blocks.eval_bump (r : ℕ → Bool) (F : ℕ) (s : Frame 48 x) (a : Reg) (d : ℕ)
    (h : s.reg a + d < 2 ^ x.length.size) :
    (bump d a).eval r F s = some (.ok (s.put a (s.reg a + d))) := by
  induction d generalizing s with
  | zero => simp [bump, series, put_same]
  | succ d ih =>
    by_cases hd : d = 0
    · subst d
      exact eval_inc r F s a (by simpa using h)
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
      have eq : bump (d' + 1 + 1) a = Code.seq (inc a) (bump (d' + 1) a) := rfl
      rw [eq, Code.eval_seq, eval_inc r F s a (by omega)]
      change (bump (d' + 1) a).eval r F (s.put a (s.reg a + 1)) = _
      rw [ih _ (by simp; omega)]
      simp only [Frame.put_reg, Frame.put_twice]
      congr 3
      omega

/-- **Overflow of a fixed stride.** Starting within the register capacity, a block of
increments rejects if its mathematical endpoint is outside the capacity. -/
theorem Blocks.eval_bump_overflow (r : ℕ → Bool) (F : ℕ) (s : Frame 48 x) (a : Reg) (d : ℕ)
    (start : s.reg a < 2 ^ x.length.size) (large : 2 ^ x.length.size ≤ s.reg a + d) :
    (bump d a).eval r F s = some (.error false) := by
  induction d generalizing s with
  | zero => omega
  | succ d ih =>
    by_cases hd : d = 0
    · subst d
      change (inc a).eval r F s = _
      simp [inc, Code.eval, tick, thenExit, Nat.not_lt.mpr large]
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
      change thenExit ((inc a).eval r F s) ((bump (d'+1) a).eval r F) = _
      by_cases h : s.reg a + 1 < 2 ^ x.length.size
      · rw [eval_inc r F s a h]
        exact ih _ (by simpa using h) (by simp; omega)
      · simp [inc, Code.eval, tick, thenExit, h]

/-- **Successful comparison guard.** A branch whose test succeeds without modifying the
frame returns that frame, and one whose test fails rejects. -/
theorem Blocks.eval_guard_bit (r : ℕ → Bool) (F : ℕ) (s : Frame 48 x) (op : Op 48) (b : Bool)
    (h : tick r s (op true false) = some (.ok (b, s))) :
    (guardR (@op)).eval r F s = if b then some (.ok s) else some (.error false) := by
  unfold guardR
  rw [Code.eval, h]
  cases b
  · exact eval_stop r F s false
  · exact eval_nop r F s

end Cslib.Complexity.USTCON.Machine
