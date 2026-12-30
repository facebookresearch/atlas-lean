/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Frame
import Mathlib.Tactic

/-! # Local loop bounds and register identities for input scans

A bounded loop can be evaluated by peeling its guard tests, or by exhibiting the states of all
iterations and a final false guard. Exact register and head updates for single scanner
instructions account for successful increments and input moves within the tape boundaries.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal

/-- **Peeling a bounded loop prefix.** If the first $d$ tests succeed and the bodies
take the indicated successive states to one another, evaluating the loop with $d+q$ guard
tests available is precisely evaluation with $q$ tests from state $d$. -/
theorem whileEval_peel {S : Type} (test : S → Option (Exit (Bool × S)))
    (body : S → Option (Exit S)) (states : ℕ → S) (d q : ℕ)
    (ok : ∀ j < d, test (states j) = some (.ok (true, states j)) ∧
      body (states j) = some (.ok (states (j + 1)))) :
    whileEval test body (d + q) (states 0) = whileEval test body q (states d) := by
  induction d generalizing states with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_add, whileEval, (ok 0 (by omega)).1]
    simp only [thenExit, ite_true, (ok 0 (by omega)).2]
    exact ih (fun j => states (j + 1)) (fun j hj => ok _ (by omega))

/-- **Finishing a bounded loop.** A loop that advances through $d$ successful guards and
then takes its false exit returns the indicated last state with any fuel strictly above $d$. -/
theorem whileEval_finish {S : Type} (test : S → Option (Exit (Bool × S)))
    (body : S → Option (Exit S)) (states : ℕ → S) {d F : ℕ} (fuel : d < F)
    (ok : ∀ j < d, test (states j) = some (.ok (true, states j)) ∧
      body (states j) = some (.ok (states (j + 1))))
    (done : test (states d) = some (.ok (false, states d))) :
    whileEval test body F (states 0) = some (.ok (states d)) := by
  obtain ⟨q, hq⟩ : ∃ q, F = d + (q + 1) := ⟨F - (d + 1), by omega⟩
  rw [hq, whileEval_peel test body states d _ ok, whileEval, done]; rfl

variable {R : ℕ} {x : List Bool}

/-- **The written register has its new value.** -/
@[simp] theorem Frame.put_reg (s : Frame R x) (r : Fin R) (v : ℕ) :
    (s.put r v).reg r = v := Function.update_self ..

/-- **A different register retains its old value.** -/
@[simp] theorem Frame.put_reg_ne (s : Frame R x) {a b : Fin R} (hne : b ≠ a) (v : ℕ) :
    (s.put a v).reg b = s.reg b := Function.update_of_ne hne ..

/-- **Writing a register twice keeps the second value.** -/
@[simp] theorem Frame.put_twice (s : Frame R x) (r : Fin R) (a b : ℕ) :
    (s.put r a).put r b = s.put r b := by simp [Frame.put, Function.update_idem]

/-- **Moving only the input head.** Set the head to the specified shifted position, clamped
to the right boundary. The data registers and logical cursor are unmodified. -/
def Frame.atHead (s : Frame R x) (j : ℕ) : Frame R x :=
  {s with pos := ⟨min j (x.length + 1), by omega⟩}

/-- **Moving the input head and writing a register commute.** -/
@[simp] theorem Frame.atHead_put (s : Frame R x) (h : ℕ) (r : Fin R) (v : ℕ) :
    (s.atHead h).put r v = (s.put r v).atHead h := rfl

/-- **Two assignments to the head position keep only the last one.** -/
@[simp] theorem Frame.atHead_atHead (s : Frame R x) (p q : ℕ) :
    (s.atHead p).atHead q = s.atHead q := rfl

/-- **Moving the input head preserves the register file.** -/
@[simp] theorem Frame.atHead_reg (s : Frame R x) (p : ℕ) : (s.atHead p).reg = s.reg := rfl

/-- **Setting the input head to its existing position preserves the frame.** -/
theorem Frame.atHead_self (s : Frame R x) {j : ℕ} (hj : s.pos.val = j) : s.atHead j = s := by
  have hp := s.pos.isLt
  cases s with | mk regs pos off =>
    simp_all [Frame.atHead, Fin.ext_iff]
    omega

/-- **An in-range head position is stored without clamping.** -/
theorem Frame.atHead_pos (s : Frame R x) {j : ℕ} (hj : j ≤ x.length + 1) :
    (s.atHead j).pos.val = j := Nat.min_eq_left hj

/-- **Sequencing passes the normal result of the first block to the second.** -/
theorem Code.eval_seq (coins : ℕ → Bool) (F : ℕ) (a b : Code R) (s : Frame R x) :
    (Code.seq a b).eval coins F s = thenExit (a.eval coins F s) (b.eval coins F) := rfl

namespace Blocks

variable (r : ℕ → Bool) (F : ℕ)

/-- **The do-nothing instruction returns its input frame.** -/
@[simp] theorem eval_nop (s : Frame 48 x) : nop.eval r F s = some (.ok s) := by
  cases h : inputTapeAt x s.pos.val <;> simp [nop, Code.eval, tick, thenExit, h]
  split <;> rfl

/-- **Clearing a register normally returns the frame with that register zeroed.** -/
@[simp] theorem eval_clear (s : Frame 48 x) (a : Reg) :
    (clear a).eval r F s = some (.ok (s.put a 0)) := rfl

/-- **Copying writes the source value to the destination and preserves the other registers.** -/
@[simp] theorem eval_copy (s : Frame 48 x) (a b : Reg) :
    (copy a b).eval r F s = some (.ok (s.put b (s.reg a))) := rfl

/-- **An increment below capacity advances the unsigned value by one.** -/
theorem eval_inc (s : Frame 48 x) (a : Reg) (h : s.reg a + 1 < 2 ^ x.length.size) :
    (inc a).eval r F s = some (.ok (s.put a (s.reg a + 1))) := by
  simp only [inc, Code.eval, tick, h, ite_true, thenExit]

/-- **A halting block returns its specified Boolean verdict.** -/
@[simp] theorem eval_stop (s : Frame 48 x) (b : Bool) :
    (stop b).eval r F s = some (.error b) := by cases b <;> rfl

/-- **A leftward input move from a positive shifted position decreases it by one.** -/
theorem eval_move_left (s : Frame 48 x) {j : ℕ} (hj : s.pos.val = j + 1) :
    (move false).eval r F s = some (.ok (s.atHead j)) := by
  have hp := s.pos.isLt
  have h : s.pos ≠ 0 := by intro eq; simp [eq] at hj
  have he : moveInputPos s.pos .neg = (s.atHead j).pos := by
    rw [moveInputPos_neg_of_ne_left s.pos h]
    apply Fin.ext
    change s.pos.val - 1 = min j (x.length + 1)
    omega
  change some (Except.ok (ε := Bool) {s with pos := moveInputPos s.pos .neg}) = _
  rw [he]
  rfl

/-- **A rightward input move before the right end marker advances one position.** -/
theorem eval_move_right (s : Frame 48 x) {j : ℕ} (hj : s.pos.val = j) (hlt : j < x.length + 1) :
    (move true).eval r F s = some (.ok (s.atHead (j + 1))) := by
  have he : moveInputPos s.pos .pos = (s.atHead (j + 1)).pos := by
    rw [moveInputPos_pos_of_ne_right s.pos (by omega)]
    apply Fin.ext
    change s.pos.val + 1 = min (j + 1) (x.length + 1)
    omega
  change some (Except.ok (ε := Bool) {s with pos := moveInputPos s.pos .pos}) = _
  rw [he]
  rfl

end Blocks
end Cslib.Complexity.USTCON.Machine
