/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.OuterLayout
import Mathlib.Tactic

/-! # Low-to-high comparison of the encoded numeral spans

The pending-bit rule extends the raw digits of a numeral to its canonical, zero-padded binary
value. In a low-to-high scan the highest differing bit seen determines the prefix order; once
both canonical lengths are covered, that order is the order of the decoded labels.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open Cslib.Complexity.BitstringSpan

/-- **Zero-extended canonical numeral.** Read the canonical bit in its range; pad the numeral
with zeros after its canonical length. -/
def digit (x : List Bool) (f : Span) (j : ℕ) : Bool :=
  decide (j < canonLen x f) && canonBit x f j

/-- **Pending implicit high bit.** Just before raw position $j$, a nonempty prefix ending in
zero leaves a pending one. It is emitted only if there is no next raw bit. -/
def pending (x : List Bool) (f : Span) (j : ℕ) : Bool :=
  decide (0 < j ∧ j ≤ f.len) && !(f.bit x (j - 1))

/-- **Physical cursor of a streaming comparison.** After $j$ bit iterations the raw cursor
is at logical position $\min(j,\ell)$ for a span of length $\ell$. -/
def digitPos (f : Span) (j : ℕ) : ℕ := f.start + f.stride * min j f.len

/-- **The raw cursor detects whether a bit remains.** This uses positive stride, not the
numeral's decoded value. -/
theorem digitPos_lt_stop {x : List Bool} {f : Span} (hf : f.Fits x) {j : ℕ} :
    digitPos f j < f.stop ↔ j < f.len := by
  simp [digitPos, Span.stop, Nat.mul_lt_mul_left hf.stride_pos]

/-- **The digit delivered by the pending-bit protocol.** A real raw bit takes precedence;
after the end the pending bit supplies exactly the zero-padded canonical digit. -/
theorem digit_read (x : List Bool) (f : Span) (j : ℕ) : digit x f j =
    if j < f.len then f.bit x j else pending x f j := by
  rcases lt_trichotomy j f.len with lo | rfl | hi
  · have ne : f.len ≠ 0 := by omega
    cases b : f.bit x (f.len - 1) <;>
      simp [digit, canonLen, ne, b, canonBit, lo, lo.trans_le (Nat.le_succ _)]
  · by_cases z : f.len = 0 <;> cases b : f.bit x (f.len-1) <;>
      simp_all [digit, canonLen, canonBit, pending, Nat.pos_iff_ne_zero]
  · have h : ¬j < f.len := by omega
    have le : ¬j ≤ f.len := by omega
    have limit : canonLen x f ≤ f.len + 1 := by unfold canonLen; split_ifs <;> omega
    simp [digit, h, pending, le, show ¬j < canonLen x f by omega]

/-- **When a streaming numeral consumes a real or implicit digit.** It is active exactly
below its canonical length, independently of the value of the digit itself. -/
theorem digit_active {x : List Bool} {f : Span} {j : ℕ} :
    j < canonLen x f ↔ j < f.len ∨ pending x f j = true := by
  rcases lt_trichotomy j f.len with lo | rfl | hi
  · have ne : f.len ≠ 0 := by omega
    cases b : f.bit x (f.len-1) <;> simp [canonLen, ne, b, lo, lo.trans_le (Nat.le_succ _)]
  · by_cases z : f.len = 0 <;> cases b : f.bit x (f.len-1) <;>
      simp_all [canonLen, pending, Nat.pos_iff_ne_zero]
  · have limit : canonLen x f ≤ f.len + 1 := by unfold canonLen; split_ifs <;> omega
    simp [pending, show ¬j ≤ f.len by omega, show ¬j < f.len by omega,
      show ¬j < canonLen x f by omega]

/-- **Pending flag after a digit.** A raw bit replaces the flag by its complement; a padded
or implicit digit clears it. -/
theorem pending_succ (x : List Bool) (f : Span) (j : ℕ) :
    pending x f (j + 1) = if j < f.len then !(f.bit x j) else false := by
  by_cases h : j < f.len <;> simp [pending, h]

/-- **Three-way comparison of finite bit prefixes.** Code zero is equality, one means that
the first unsigned prefix is smaller, and two means it is larger. -/
def cmpCode (a b : ℕ) : ℕ := if a = b then 0 else if a < b then 1 else 2

/-- **Most significant differing bit determines unsigned order.** Extending two low-bit
prefixes by equal high bits retains their comparison. When the new bits differ the second
bit gives the new comparison, irrespective of the lower bits. -/
theorem cmp_prefix_succ (a b : ℕ → Bool) (j : ℕ) :
    cmpCode (bitsVal a (j+1)) (bitsVal b (j+1)) = if a j = b j then
      cmpCode (bitsVal a j) (bitsVal b j) else if b j then 1 else 2 := by
  have ha := bitsVal_lt a j
  have hb := bitsVal_lt b j
  cases h₁ : a j <;> cases h₂ : b j <;> simp [bitsVal, h₁, h₂, cmpCode] <;> split_ifs <;> omega

private theorem bits_padded (x : List Bool) (f : Span) (n : ℕ) (h : canonLen x f ≤ n) :
    bitsVal (digit x f) n = fieldVal x f := by
  induction n, h using Nat.le_induction with
  | base =>
    apply bitsVal_congr
    intro i hi
    simp [digit, hi]
  | succ n h ih => simp [bitsVal, digit, Nat.not_lt.mpr h, ih]

/-- **Comparison after both streams finish.** Reading padded digits through the longer
canonical length compares the actual decoded values of the two spans. -/
theorem cmp_prefix_done (x : List Bool) (f g : Span) {j : ℕ}
    (hf : canonLen x f ≤ j) (hg : canonLen x g ≤ j) :
    cmpCode (bitsVal (digit x f) j) (bitsVal (digit x g) j) =
      cmpCode (fieldVal x f) (fieldVal x g) := by rw [bits_padded x f j hf, bits_padded x g j hg]

end Cslib.Complexity.USTCON.Machine
