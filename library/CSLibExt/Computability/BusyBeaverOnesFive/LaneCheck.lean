/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Cycle
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import all CSLibExt.Computability.BusyBeaverOnesFive.Cells
import all CSLibExt.Computability.BusyBeaverOnesFive.Blocks
import all CSLibExt.Computability.BusyBeaverOnesFive.March
import Mathlib.Tactic

/-!
# Checking single lanes

Some tables get a certificate of their own that shows that all machines that follow it are good: the
machine reaches its only undefined instruction, or it runs in a cycle.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- A certificate for one table. -/
inductive LaneCert where
  /-- the only undefined instruction is reached -/
  | halt
  /-- a cycle (see `cycleCheck`), of the mirror image if `m` holds -/
  | cycle (m : Bool) (N a j n : ℕ)

section Kernel

/-- Check a certificate for the table with code `T`. -/
noncomputable def LaneCert.check (T : ℕ) (c : LaneCert) : Bool :=
  LaneCert.rec (motive := fun _ => Bool) (blockCheck T 11 1000000 47176866 1000000)
    (fun m N a j n => withTable T fun t t' =>
      cycleCheck (Bool.rec (motive := fun _ => Ten Ins) t t' m) N a j n) c

/-- The bits of lane `i` of a list of numbers, the first number giving the lowest bit. -/
noncomputable def gather (i : ℕ) (cs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun c _ ih => Nat.add (Nat.mod (Nat.shiftRight c i) 2) (Nat.mul 2 ih)) cs

/-- The columns of a table in the order of the bits of a code. -/
def Tab.cols (t : Tab ℕ) : List ℕ :=
  [t.w.a0, t.d.a0, t.n0.a0, t.n1.a0, t.n2.a0, t.w.a1, t.d.a1, t.n0.a1, t.n1.a1, t.n2.a1,
    t.w.b0, t.d.b0, t.n0.b0, t.n1.b0, t.n2.b0, t.w.b1, t.d.b1, t.n0.b1, t.n1.b1, t.n2.b1,
    t.w.c0, t.d.c0, t.n0.c0, t.n1.c0, t.n2.c0, t.w.c1, t.d.c1, t.n0.c1, t.n1.c1, t.n2.c1,
    t.w.d0, t.d.d0, t.n0.d0, t.n1.d0, t.n2.d0, t.w.d1, t.d.d1, t.n0.d1, t.n1.d1, t.n2.d1,
    t.w.e0, t.d.e0, t.n0.e0, t.n1.e0, t.n2.e0, t.w.e1, t.d.e1, t.n0.e1, t.n1.e1, t.n2.e1]

/-- The code of the table of lane `i`. -/
noncomputable def laneCode (t : Tab ℕ) (i : ℕ) : ℕ := Nat.shiftLeft (gather i t.cols) 10

end Kernel

theorem testBit_gather (i : ℕ) (cs : List ℕ) (m : ℕ) :
    (gather i cs).testBit m = (cs.getD m 0).testBit i := by
  induction cs generalizing m with
  | nil => simp [gather]
  | cons c cs ih =>
    have e : Nat.mod (Nat.shiftRight c i) 2 = c / 2 ^ i % 2 := by
      rw [show Nat.shiftRight c i = c >>> i from rfl, Nat.shiftRight_eq_div_pow]
      rfl
    change (Nat.mod (Nat.shiftRight c i) 2 + 2 * gather i cs).testBit m = _
    rw [e]
    cases m with
    | zero =>
      rw [Nat.testBit_zero, List.getD_cons_zero, Nat.testBit_eq_decide_div_mod_eq]
      exact decide_eq_decide.mpr (by omega)
    | succ m =>
      rw [List.getD_cons_succ, ← ih m, Nat.testBit_succ]
      congr 1
      omega

theorem testBit_laneCode (t : Tab ℕ) (i m : ℕ) :
    (laneCode t i).testBit (10 + m) = (t.cols.getD m 0).testBit i := by
  unfold laneCode
  rw [show Nat.shiftLeft (gather i t.cols) 10 = gather i t.cols <<< 10 from rfl,
    Nat.testBit_shiftLeft, show 10 + m - 10 = m by omega, testBit_gather]
  simp

theorem codeTab_bits (T : ℕ) (q : Fin 5) (a : Bool) :
    (codeTab T).w.at q a = T.testBit (10 + 5 * (2 * q.val + a.toNat)) ∧
    (codeTab T).d.at q a = T.testBit (10 + (5 * (2 * q.val + a.toNat) + 1)) ∧
    (codeTab T).code q a = (T.testBit (10 + (5 * (2 * q.val + a.toNat) + 2)),
      T.testBit (10 + (5 * (2 * q.val + a.toNat) + 3)),
      T.testBit (10 + (5 * (2 * q.val + a.toNat) + 4))) := by
  fin_cases q <;> cases a <;> exact ⟨rfl, rfl, rfl⟩

theorem lane_bits (t : Tab ℕ) (i : ℕ) (q : Fin 5) (a : Bool) :
    (t.lane i).w.at q a = (t.cols.getD (5 * (2 * q.val + a.toNat)) 0).testBit i ∧
    (t.lane i).d.at q a = (t.cols.getD (5 * (2 * q.val + a.toNat) + 1) 0).testBit i ∧
    (t.lane i).code q a = ((t.cols.getD (5 * (2 * q.val + a.toNat) + 2) 0).testBit i,
      (t.cols.getD (5 * (2 * q.val + a.toNat) + 3) 0).testBit i,
      (t.cols.getD (5 * (2 * q.val + a.toNat) + 4) 0).testBit i) := by
  fin_cases q <;> cases a <;> exact ⟨rfl, rfl, rfl⟩

theorem tabFits_laneCode {t : Tab ℕ} {i : ℕ} {M : Machine 5} (hM : TabFits (t.lane i) M) :
    TabFits (codeTab (laneCode t i)) M := by
  intro q a
  obtain ⟨h₁, h₂, h₃⟩ := codeTab_bits (laneCode t i) q a
  obtain ⟨h₄, h₅, h₆⟩ := lane_bits t i q a
  rw [h₁, h₂, h₃, testBit_laneCode, testBit_laneCode, testBit_laneCode, testBit_laneCode,
    testBit_laneCode, ← h₄, ← h₅, ← h₆]
  exact hM q a

theorem LaneCert.good {T : ℕ} {c : LaneCert} (h : c.check T = true) {M : Machine 5}
    (hM : TabFits (codeTab T) M) : Good M := by
  cases c with
  | halt => exact .inl (goodAt_of_blockCheck h hM)
  | cycle m N a j n =>
    unfold check at h
    dsimp only at h
    rw [withTable_eq] at h
    cases m with
    | false => exact good_of_not_halts (not_halts_of_cycleCheck h (table_fits hM))
    | true => exact good_of_not_halts fun hh =>
        not_halts_of_cycleCheck h (fits_mirror (table_fits hM)) ((halts_mirror M).mpr hh)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
