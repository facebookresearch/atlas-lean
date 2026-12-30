/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.ScanRules
import Mathlib.Tactic

/-! # Input seeking and frame-bit reads

With the head on the first bit, register 1 holding one, and an in-range address outside register
7, more than $N$ local guard tests suffice to read the addressed bit. Register 7 records the
offset, register 8 receives the bit, and the head returns without advancing the logical coin
stream.
-/

public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.FOTC.Internal

variable {x : List Bool} (r : ℕ → Bool) {F : ℕ}

private theorem test_data (s : Frame 48 x) {j : ℕ} (hp : s.pos.val = j + 1) (hj : j < x.length) :
    tick r s (onData true false) = some (.ok (true, s)) := by
  simp only [onData, tick, inputTapeAt, hp, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    List.getElem?_eq_getElem hj]
  cases x[j] <;> rfl

private theorem test_left (s : Frame 48 x) (hp : s.pos.val = 0) :
    tick r s (onData true false) = some (.ok (false, s)) := by simp [onData, tick, inputTapeAt, hp]

/-- **Rewind a data-cell input position.** From any shifted head position $p$ with
$0\le p\le |x|$, the leftward loop reaches the left boundary without changing a register
or consuming a bit. It evaluates $p+1$ guards. -/
theorem eval_rewind (s : Frame 48 x) {p : ℕ} (hp : s.pos.val = p) (hpn : p ≤ x.length)
    (hf : p < F) : (Code.loop onData (move false)).eval r F s = some (.ok (s.atHead 0)) := by
  let st (j : ℕ) := s.atHead (p - j)
  have start : st 0 = s := by simpa only [st, Nat.sub_zero] using s.atHead_self hp
  have pos (j : ℕ) : (st j).pos.val = p - j := s.atHead_pos (by omega)
  change whileEval _ _ _ _ = _
  rw [← start]
  have fin := whileEval_finish (fun u => tick r u (onData true false)) ((move false).eval r F) st hf
  have done : tick r (st p) (onData true false) = some (.ok (false, st p)) :=
    test_left r _ (by rw [pos]; omega)
  have step (j : ℕ) (hj : j < p) : tick r (st j) (onData true false) = some (.ok (true, st j)) ∧
      (move false).eval r F (st j) = some (.ok (st (j + 1))) := by
    have h : (st j).pos.val = (p - (j + 1)) + 1 := by rw [pos]; omega
    exact ⟨test_data r _ h (by omega), (eval_move_left r F _ h).trans rfl⟩
  simpa [st] using fin step done

/-- **Seeking by an offset counter.** With the head initially at the first bit, clearing
scratch register 7 and advancing until it equals the requested offset $a<|x|$ puts the head
on bit $a$. This takes $a$ loop iterations and a final guard. -/
theorem eval_seek (s : Frame 48 x) (addr : Reg) (ha : addr ≠ 7) (hp : s.pos.val = 1)
    (hn : s.reg addr < x.length) (hf : s.reg addr < F) :
    (series [clear 7, .loop (ltR 7 addr) (series [move true, inc 7])]).eval r F s =
      some (.ok ((s.put 7 (s.reg addr)).atHead (s.reg addr + 1))) := by
  let A := s.reg addr
  let st (i : ℕ) := (s.put 7 i).atHead (i + 1)
  have pos (j : ℕ) (hj : j ≤ A) : (st j).pos.val = j + 1 :=
    (s.put 7 j).atHead_pos (by dsimp [A] at hj; omega)
  have start : st 0 = s.put 7 0 := (s.put 7 0).atHead_self hp
  simp only [series, Code.eval_seq, eval_clear, thenExit]
  change whileEval _ _ F (s.put 7 0) = some (.ok (st A))
  rw [← start]
  apply whileEval_finish _ _ st (d := A) hf
  · intro j hj
    have hreg : (st j).reg 7 = j := by simp [st]
    have hadd : (st j).reg addr = A := by simp [st, ha, A]
    refine ⟨by simp [tick, ltR, hreg, hadd, hj], ?_⟩
    have hlt : j + 1 < x.length + 1 := by dsimp [A] at hj; omega
    have hb : j + 1 < 2 ^ x.length.size := lt_of_le_of_lt (by omega) (Nat.lt_size_self _)
    simp only [Code.eval_seq, eval_move_right r F _ (pos j hj.le) hlt, thenExit]
    rw [eval_inc r F _ _ (by simpa [hreg] using hb)]
    simp [st]
  · simp [ltR, tick, st, ha, A]

private theorem then_assoc {A B C : Type} (z : Option (Exit A))
    (f : A → Option (Exit B)) (g : B → Option (Exit C)) :
    thenExit (thenExit z f) g = thenExit z (fun a => thenExit (f a) g) := by
  cases z with
  | none => rfl
  | some z => cases z <;> rfl

/-- **Splitting a sequence of blocks.** Evaluating two concatenated lists of blocks runs the
first list and passes its normal result to the second, propagating an early halt or timeout. -/
theorem eval_series_append (a b : List Block) (s : Frame 48 x) :
    (series (a ++ b)).eval r F s = thenExit ((series a).eval r F s) ((series b).eval r F) := by
  induction a generalizing s with
  | nil => simp [series, thenExit]
  | cons a as ih =>
    cases as with
    | nil => cases b with
      | nil =>
        simp only [List.append_nil, series]
        cases h : Code.eval r F a s with
        | none => rfl
        | some o => cases o <;> simp [thenExit]
      | cons b bs => rfl
    | cons c cs => simp only [List.cons_append, series, Code.eval_seq, then_assoc]; exact congrArg
                     (thenExit (a.eval r F s)) (funext ih)

/-- **Reading an addressed input bit.** When the input head is on the first bit, register 1
holds one, and the address is in range and is not scratch register 7, the scanner reads the
addressed bit into register 8 and returns to the first bit. Register 7 ends at the offset;
all other registers and the logical coin cursor are preserved. -/
theorem eval_readAt (s : Frame 48 x) (addr : Reg) (ha : addr ≠ 7) (hp : s.pos.val = 1)
    (h1 : s.reg 1 = 1) (hn : s.reg addr < x.length) (hf : x.length < F) :
    (readAt addr).eval r F s =
      some (.ok ((s.put 7 (s.reg addr)).put 8 (x[s.reg addr].toNat))) := by
  let A := s.reg addr
  let sought := (s.put 7 A).atHead (A + 1)
  let bit := x[A]'hn
  let read := sought.put 8 bit.toNat
  have hpos : sought.pos.val = A + 1 := (s.put 7 A).atHead_pos (by omega)
  have hs : inputTapeAt x sought.pos.val = some bit := by
    simp [inputTapeAt, hpos, bit]
  have one : sought.reg 1 = 1 := by simp [sought, h1, Frame.put, Function.update_of_ne]
  let get : Block := .branch onData
    (.branch (fun yes no => .inBranch no no yes) (copy 1 8) (clear 8)) (stop false)
  have got : get.eval r F sought = some (.ok read) := by
    cases hb : bit <;> simp [get, Code.eval, onData, copy, clear, tick, hs, hb, thenExit, read, one]
  change (series ([clear 7, .loop (ltR 7 addr) (series [move true, inc 7])] ++
    [get, .loop onData (move false), move true])).eval r F s = _
  rw [eval_series_append, eval_seek r s addr ha hp hn (by omega)]
  change (series [get, .loop onData (move false), move true]).eval r F sought = _
  simp only [series, Code.eval_seq, got, thenExit]
  have hrp : read.pos.val = A + 1 := hpos
  rw [eval_rewind r read hrp (by dsimp [A]; omega) (by dsimp [A]; omega)]
  change (move true).eval r F (read.atHead 0) = _
  rw [eval_move_right r F _ (Frame.atHead_pos read (j := 0) (by omega)) (by omega)]
  have finalHead : (s.put 7 A |>.put 8 bit.toNat).pos.val = 1 := hp
  simp [read, sought, Frame.atHead_self _ finalHead, A, bit]

end Cslib.Complexity.USTCON.Machine.Blocks
