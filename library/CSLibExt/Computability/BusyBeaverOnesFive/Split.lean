/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
public import CSLibExt.Computability.BusyBeaverOnesFive.Cover
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.Weights
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cells
import all CSLibExt.Computability.BusyBeaverOnesFive.March
import all CSLibExt.Computability.BusyBeaverOnesFive.LaneCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.Cover
import Mathlib.Tactic

/-!
# Tables that reach one of several undefined instructions

If a machine reaches an undefined instruction early and its table has more of them, then every
choice for this instruction gives a new table.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

section Kernel

/-- After `n` steps, which start with `N` blank cells on the left, the machine with the table `T`
scans the symbol `s` in the state `q`. -/
noncomputable def arrives (T N n : ℕ) (q : St) (s : Bool) : Bool :=
  withTable T fun t _ => march t (fun q' _ r => and (same q q')
    (List.rec (motive := fun _ => Bool) (sameBit s false) (fun s' _ _ => sameBit s s') r)) n .a
    (blanks N) []

/-- The machine reaches the undefined instruction of the state `q` and the symbol `s` early, and
the list `h` contains all tables in which this instruction is defined. -/
noncomputable def splitCheck (T N n : ℕ) (q : St) (s : Bool) (h : Hard) : Bool :=
  and (and (Nat.blt n 4000) (arrives T N n q s))
    ((fun c a => and (Nat.beq (digits T c a) 0) (and (Nat.beq h.n 20)
      (allBelow (fun i => Nat.beq (laneCode h.t i) (Nat.lor T (Nat.shiftLeft (Nat.add i 4)
        (Nat.add (Nat.mul 10 c) (Nat.mul 5 a))))) 20)))
      (St.rec (motive := fun _ => ℕ) 1 2 3 4 5 q) (Bool.rec (motive := fun _ => ℕ) 0 1 s))

end Kernel

theorem tabFits_of_laneCode {t : Tab ℕ} {i : ℕ} {M : Machine 5}
    (hM : TabFits (codeTab (laneCode t i)) M) : TabFits (t.lane i) M := by
  intro q a
  obtain ⟨h₁, h₂, h₃⟩ := codeTab_bits (laneCode t i) q a
  obtain ⟨h₄, h₅, h₆⟩ := lane_bits t i q a
  have h := hM q a
  rwa [h₁, h₂, h₃, testBit_laneCode, testBit_laneCode, testBit_laneCode, testBit_laneCode,
    testBit_laneCode, ← h₄, ← h₅, ← h₆] at h

theorem exists_digits (x : Fin 2) (y : Move) (q : Fin 5) : ∃ i < 20,
    sym ((i + 4).testBit 0) = x ∧ dir ((i + 4).testBit 1) = y ∧
      ((i + 4).testBit 2, (i + 4).testBit 3, (i + 4).testBit 4) = bitsOf q := by
  cases y <;> revert x q <;> decide

/-- A machine follows the table that defines one more instruction in the same way. -/
theorem tabFits_child {T I : ℕ} {M : Machine 5} (hM : TabFits (codeTab T) M) {q q₁ : Fin 5}
    {s : Bool} (hI : I < 32) (hT : digits T (q.val + 1) s.toNat = 0)
    (hbits : (I.testBit 2, I.testBit 3, I.testBit 4) = bitsOf q₁)
    (h : M q (sym s) = (sym (I.testBit 0), dir (I.testBit 1), some q₁)) :
    TabFits (codeTab (Nat.lor T (Nat.shiftLeft I (10 * (q.val + 1) + 5 * s.toNat)))) M := by
  have hbit : ∀ (q' : Fin 5) (a : Bool), ∀ j < 5,
      (Nat.lor T (Nat.shiftLeft I (10 * (q.val + 1) + 5 * s.toNat))).testBit
        (10 + (5 * (2 * q'.val + a.toNat) + j)) =
      if q' = q ∧ a = s then I.testBit j
      else T.testBit (10 + (5 * (2 * q'.val + a.toNat) + j)) := by
    intro q' a j hj
    have ha : a.toNat ≤ 1 := Bool.toNat_le a
    have hs : s.toNat ≤ 1 := Bool.toNat_le s
    rw [testBit_lor, testBit_shl]
    split_ifs with heq
    · obtain ⟨rfl, rfl⟩ := heq
      have h₀ : T.testBit (10 + (5 * (2 * q'.val + a.toNat) + j)) = false := by
        have := congrArg (·.testBit j) hT
        change ((T >>> (10 * (q'.val + 1) + 5 * a.toNat)) % 2 ^ 5).testBit j = _ at this
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and,
          Nat.zero_testBit] at this
        rwa [show 10 + (5 * (2 * q'.val + a.toNat) + j) =
          10 * (q'.val + 1) + 5 * a.toNat + j by ring]
      rw [h₀, decide_eq_true (by omega), Bool.false_or, Bool.true_and]
      congr 1
      omega
    · have hne : q'.val ≠ q.val ∨ a.toNat ≠ s.toNat := by
        by_contra! hc
        exact heq ⟨Fin.ext hc.1, by cases a <;> cases s <;> simp_all⟩
      by_cases hle : 10 * (q.val + 1) + 5 * s.toNat ≤ 10 + (5 * (2 * q'.val + a.toNat) + j)
      · rw [Nat.testBit_lt_two_pow (hI.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num)
          (show 5 ≤ 10 + (5 * (2 * q'.val + a.toNat) + j) - (10 * (q.val + 1) + 5 * s.toNat) by
            omega)))]
        simp
      · rw [decide_eq_false hle]
        simp
  intro q' a
  obtain ⟨h₁, h₂, h₃⟩ := codeTab_bits (Nat.lor T (Nat.shiftLeft I (10 * (q.val + 1) + 5 * s.toNat)))
    q' a
  obtain ⟨h₄, h₅, h₆⟩ := codeTab_bits T q' a
  have h₀ := hbit q' a 0 (by norm_num)
  simp only [Nat.add_zero] at h₀
  rw [h₁, h₂, h₃, h₀, hbit q' a 1 (by norm_num), hbit q' a 2 (by norm_num),
    hbit q' a 3 (by norm_num), hbit q' a 4 (by norm_num)]
  by_cases heq : q' = q ∧ a = s
  · simp only [ite_eq_left heq]
    obtain ⟨rfl, rfl⟩ := heq
    exact .inr ⟨q₁, hbits, h⟩
  · simp only [ite_eq_right heq]
    rw [← h₄, ← h₅, ← h₆]
    exact hM q' a

theorem known_of_split {T N n : ℕ} {q : St} {s : Bool} {h : Hard}
    (H : splitCheck T N n q s h = true) (hh : h.Good) : Known T := by
  obtain ⟨H₁, H₂⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨hn, H₁⟩ := Bool.and_eq_true_iff.mp H₁
  have hn : n < 4000 := (Nat.blt_eq ..).mp hn
  obtain ⟨hT, hlist⟩ : digits T (q.fin.val + 1) s.toNat = 0 ∧ (h.n = 20 ∧ ∀ i < 20, laneCode h.t i =
      Nat.lor T (Nat.shiftLeft (i + 4) (10 * (q.fin.val + 1) + 5 * s.toNat))) := by
    simp only [Bool.and_eq_true_iff] at H₂
    obtain ⟨h₁, h₂, h₃⟩ := H₂
    have h₃ := fun i hi => Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp h₃ i hi)
    refine ⟨?_, Nat.eq_of_beq_eq_true h₂, fun i hi => (h₃ i hi).trans ?_⟩
    · have h₁ := Nat.eq_of_beq_eq_true h₁
      cases q <;> cases s <;> exact h₁
    · cases q <;> cases s <;> rfl
  intro M hM
  rw [arrives, withTable_eq] at H₁
  obtain ⟨q', l, r, hk, hgo⟩ := march_sound H₁
  obtain ⟨hq, hs⟩ := Bool.and_eq_true_iff.mp hk
  obtain rfl := same_eq hq
  have hs : r.headD false = s := by
    cases r with
    | nil => exact (sameBit_eq hs).symm
    | cons b r => exact (sameBit_eq hs).symm
  have hstart : Program.Describes ⟨blanks N ++ [], St.a.fin, []⟩ (initial 5) := by
    refine ⟨rfl, fun n => ?_, fun _ => by simp [initial_five, sym]⟩
    rw [List.append_nil, blanks_eq]
    by_cases hn : n < N <;> simp [initial_five, sym, hn]
  have hend := hstart.go (table_fits hM) (hgo [])
  have hscan : (run M n).tape (run M n).head = sym s := by
    have := hend.right 0
    rwa [Nat.cast_zero, add_zero, ← Program.headD_eq, hs] at this
  rcases hnext : M q.fin (sym s) with ⟨x, y, _ | q₁⟩
  · refine good_of_haltsWithin (t := n + 1) ?_ (by omega)
    have hstate : (run M n).state = some q.fin := hend.state
    rw [HaltsWithin, run_succ, step_state_of_some M hstate, hscan, hnext]
  · obtain ⟨i, hi, rfl, rfl, hbits⟩ := exists_digits x y q₁
    refine hh i (hlist.1 ▸ hi) M (tabFits_of_laneCode ?_)
    rw [hlist.2 i hi]
    exact tabFits_child hM (by omega) hT hbits hnext

theorem known_of_covers {h : Hard} {T : ℕ} (H : Nat.beq (laneCode h.t 0) T = true)
    (hh : h.Covers 1) : Known T := fun M hM =>
  hh 0 rfl M (tabFits_of_laneCode ((Nat.eq_of_beq_eq_true H).symm ▸ hM))

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
