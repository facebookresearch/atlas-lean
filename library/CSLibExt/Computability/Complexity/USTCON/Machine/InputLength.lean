/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.TapeReads
import Mathlib.Tactic

/-! # Measuring the input and initializing the scanner constants

Starting on the first bit with registers 1 and 2 zero, the scan needs more than $N$ local guard
tests and enough register capacity to store two. It writes the input length and both constants,
returns the head to the first bit, and consumes no coins.
-/

public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open _root_.Turing Cslib.Complexity.FOTC.Internal

variable {x : List Bool} (r : ℕ → Bool) {F : ℕ}

/-- **Length scan and rewind.** Starting on the first bit with registers 1 and 2 zero and
at least two representable positive register values, the input-measurement block leaves the
head on the first bit, writes $|x|,1,2$ into registers 3, 1, 2, and preserves the rest of
the frame, including its coin cursor. Each input scan uses at most $|x|+1$ guard tests. -/
theorem eval_measureInput (s : Frame 48 x) (hp : s.pos.val = 1)
    (h1 : s.reg 1 = 0) (h2 : s.reg 2 = 0) (hw : 2 < 2 ^ x.length.size) (hf : x.length < F) :
    measureInput.eval r F s = some (.ok (((s.put 3 x.length).put 1 1).put 2 2)) := by
  let st (i : ℕ) := (s.put 3 i).atHead (i + 1)
  have start : st 0 = s.put 3 0 := (s.put 3 0).atHead_self hp
  have pos {j : ℕ} (hj : j ≤ x.length) : (st j).pos.val = j + 1 :=
    (s.put 3 j).atHead_pos (by omega)
  let scan := Code.loop onData (series [inc 3, move true])
  have hscan : scan.eval r F (s.put 3 0) = some (.ok (st x.length)) := by
    rw [← start]
    apply whileEval_finish _ _ st hf
    · intro j hj
      have sym : inputTapeAt x (st j).pos.val = some x[j] := by simp [inputTapeAt, pos hj.le]
      constructor
      · cases hb : x[j] <;> simp [onData, tick, sym, hb]
      · have reg : (st j).reg 3 = j := by simp [st]
        have cap : (st j).reg 3 + 1 < 2 ^ x.length.size := by
          rw [reg]; exact lt_of_le_of_lt hj (Nat.lt_size_self _)
        have hpos : ((st j).put 3 ((st j).reg 3 + 1)).pos.val = j + 1 := pos hj.le
        simp only [series, Code.eval_seq, eval_inc r F _ _ cap, thenExit]
        rw [eval_move_right r F _ hpos (by omega)]
        simp [st]
    · simp [onData, tick, inputTapeAt, pos (le_refl x.length)]
  change (series ([clear 3, scan] ++
    [move false, .loop onData (move false), move true, inc 1, inc 2, inc 2])).eval r F s = _
  rw [eval_series_append]
  simp only [series, Code.eval_seq, eval_clear, thenExit, hscan]
  rw [eval_move_left r F _ (pos (le_refl _))]
  have rewpos : ((st x.length).atHead x.length).pos.val = x.length :=
    Frame.atHead_pos _ (by omega)
  simp only [eval_rewind r _ rewpos (le_refl _) hf]
  have hleft := Frame.atHead_pos ((st x.length).atHead x.length) (j := 0) (by omega)
  simp only [eval_move_right r F _ hleft (by omega)]
  have same : (s.put 3 x.length).atHead 1 = s.put 3 x.length := Frame.atHead_self _ hp
  simp only [st, Frame.atHead_atHead, same]
  have a : (s.put 3 x.length).reg 1 = 0 := by simp [Frame.put, Function.update_of_ne, h1]
  have b : ((s.put 3 x.length).put 1 1).reg 2 = 0 := by simp [Frame.put, Function.update_of_ne, h2]
  rw [eval_inc r F _ 1 (by rw [a]; omega)]
  simp only [a, Nat.zero_add]
  rw [eval_inc r F _ 2 (by rw [b]; omega)]
  simp only [b, Nat.zero_add]
  rw [eval_inc r F _ 2 (by simp [hw])]
  simp

end Cslib.Complexity.USTCON.Machine.Blocks
