/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Writes
public import CSLibExt.Computability.Complexity.USTCON.Machine.TapeReads
public import CSLibExt.Computability.Complexity.USTCON.Input
import Mathlib.Tactic

/-! # One iteration of the self-delimiting frame scanner

A zero tag ends the frame. A one tag requires room for a payload cell and advances the cursor by
two strides; a missing cell or a tag read at the end rejects. These register effects assume
initialized scanner constants and an in-bounds, aligned span.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan Cslib.Complexity.FOTC.Internal

variable {x : List Bool}

/-- **Scratch set for one scan iteration.** Only the read counter and bit (7 and 8), the
physical scan position (26), and the completion flag (27) change inside the frame loop. -/
def scanScratch : Finset Reg := {7, 8, 26, 27}

/-- **Body of the frame scan.** Check and read the current tag. A terminator sets the done
flag. A data tag must be followed by a payload cell; advance over that cell without reading it. -/
def scanBody (limit : Reg) (stride : ℕ) : Block := series [guardR (ltR 26 limit), readAt 26,
  bump stride 26, .branch (eqR 8 0) (copy 1 27) (series [guardR (ltR 26 limit), bump stride 26])]

/-- **State after a readable tag.** Scratch registers record the address and scanned bit;
the physical cursor advances from the tag by one stride. -/
def afterTag (s : Frame 48 x) (atPos stride : ℕ) (b : Bool) : Frame 48 x :=
  (((s.put 7 atPos).put 8 b.toNat).put 26 (atPos + stride))

private theorem ltGuard (r : ℕ → Bool) (F : ℕ) (s : Frame 48 x) (a b : Reg) :
    (guardR (ltR a b)).eval r F s =
      if s.reg a < s.reg b then some (.ok s) else some (.error false) := by
  rw [eval_guard_bit r F s (ltR a b) (decide (s.reg a < s.reg b)) (by simp [tick, ltR])]
  simp

/-- **Frame scan at the end of a span.** When the cursor reaches or passes the exclusive
endpoint, attempting another iteration rejects before reading a bit. -/
theorem eval_scanBody_out (r : ℕ → Bool) (F : ℕ) (s : Frame 48 x) (limit : Reg) (stride : ℕ)
    (hout : s.reg limit ≤ s.reg 26) : (scanBody limit stride).eval r F s = some (.error false) := by
  simp only [scanBody, series, Code.eval_seq, ltGuard, Nat.not_lt.mpr hout, ite_false, thenExit]

/-- **Frame scan with a readable tag.** Assume the cursor is inside the span and its stride
reaches at most the exclusive endpoint, which fits in the input. A zero tag finishes. A one
tag requires a whole further stride for its payload. In the latter case the cursor advances
by two strides and the completion flag is preserved. -/
theorem eval_scanBody_in (r : ℕ → Bool) {F : ℕ} (s : Frame 48 x) (limit : Reg) (stride : ℕ)
    (hl : limit ∉ scanScratch) (hp : s.pos.val = 1) (h₀ : s.reg 0 = 0) (h₁ : s.reg 1 = 1)
    (hread : s.reg 26 < s.reg limit) (hnext : s.reg 26 + stride ≤ s.reg limit)
    (hfit : s.reg limit ≤ x.length) (hf : x.length < F)
    (hcell : s.reg 26 + stride < s.reg limit → s.reg 26 + 2 * stride ≤ s.reg limit) :
    let p := s.reg 26
    let b := x[p]'(by omega)
    let st := afterTag s p stride b
    (scanBody limit stride).eval r F s =
      if b then (if p + stride < s.reg limit then some (.ok (st.put 26 (p + 2 * stride)))
        else some (.error false)) else some (.ok (st.put 27 1)) := by
  let p := s.reg 26
  let b := x[p]'(by dsimp [p]; omega)
  let u := (s.put 7 p).put 8 b.toNat
  let v := u.put 26 (p + stride)
  have hl' : limit ≠ 7 ∧ limit ≠ 8 ∧ limit ≠ 26 ∧ limit ≠ 27 := by simpa [scanScratch] using hl
  have reg26 : u.reg 26 = p := by simp [u, Frame.put, Function.update_of_ne, p]
  have lim : v.reg limit = s.reg limit := by simp [v, u, Frame.put, Function.update_of_ne, hl']
  have zero : v.reg 0 = 0 := by simp [v, u, Frame.put, Function.update_of_ne, h₀]
  have one : v.reg 1 = 1 := by simp [v, u, Frame.put, Function.update_of_ne, h₁]
  have bit : v.reg 8 = b.toNat := by simp [v, u, Frame.put, Function.update_of_ne]
  have cur : v.reg 26 = p + stride := by simp [v]
  have cap := Nat.lt_size_self x.length
  change (scanBody limit stride).eval r F s = if b then (if p + stride < s.reg limit then
    some (.ok (v.put 26 (p + 2 * stride))) else some (.error false)) else some (.ok (v.put 27 1))
  simp only [scanBody, series, Code.eval_seq, ltGuard, hread, ite_true, thenExit,
    eval_readAt r s 26 (by decide) hp h₁ (hread.trans_le hfit) hf]
  change thenExit ((bump stride 26).eval r F u) _ = _
  simp only [eval_bump r F u 26 stride (by rw [reg26]; dsimp [p]; omega), reg26, thenExit]
  change (Code.branch (eqR 8 0) (copy 1 27) (series [guardR (ltR 26 limit), bump stride 26])).eval
    r F v = _
  cases hb : b with
  | false => simp [Code.eval, tick, eqR, bit, hb, zero, copy, one, thenExit]
  | true =>
    simp only [Code.eval, tick, eqR, bit, hb, Bool.toNat_true, zero, Nat.one_ne_zero, ite_false,
      thenExit, ite_true, Bool.false_eq_true]
    simp only [series, Code.eval_seq, ltGuard, lim, cur]
    split
    · rename_i yes
      have bound : v.reg 26 + stride < 2 ^ x.length.size := by
        rw [cur]; have hs := hcell yes; omega
      simp only [thenExit, eval_bump r F v 26 stride bound, cur, Nat.mul_comm 2 stride]
      congr 3; omega
    · rfl

end Cslib.Complexity.USTCON.Machine.Blocks
