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
import all CSLibExt.Computability.BusyBeaverOnesFive.Loops
import all CSLibExt.Computability.BusyBeaverOnesFive.Batch
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.Saturate
import all CSLibExt.Computability.BusyBeaverOnesFive.Pipeline
import all CSLibExt.Computability.BusyBeaverOnesFive.LaneCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.Labels
import Mathlib.Tactic

/-!
# Certificates for a list of tables

The tables that are left after the search are divided into groups with labels of similar size and
single tables with other certificates. Together they have to cover the whole list.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver

/-- All machines that follow a table of the list with a number in the set `m` are good. -/
def Hard.Covers (h : Hard) (m : ℕ) : Prop :=
  ∀ i, m.testBit i = true → ∀ M, TabFits (h.t.lane i) M → busyBeaverOnes_five_wanted.Good M

theorem Hard.Covers.lor {h : Hard} {a b : ℕ} (ha : h.Covers a) (hb : h.Covers b) :
    h.Covers (Nat.lor a b) := by
  intro i hi
  rw [testBit_lor, Bool.or_eq_true_iff] at hi
  exact hi.elim (ha i) (hb i)

theorem Hard.Covers.good {h : Hard} {m : ℕ} (hm : h.Covers m)
    (H : Nat.beq (Nat.land (full h.n) m) (full h.n) = true) : h.Good := by
  intro i hi
  have h₀ := congrArg (fun m => m.testBit i) (Nat.eq_of_beq_eq_true H)
  have hone : (full h.n).testBit i = true := by rw [testBit_full, decide_eq_true hi]
  simp only [testBit_land, hone, Bool.true_and] at h₀
  exact hm i h₀

theorem Hard.covers_of_labelled {h : Hard} {m w : ℕ} {l r : Side}
    (H : h.keep m (fun h' => h'.labelled w l r) = true) : h.Covers m := by
  obtain ⟨h', hh', hkeep⟩ := Hard.keep_sound H
  exact hkeep (Hard.good_of_labelled hh')

/-- Certificates for single tables; the entries are the numbers of the tables. -/
noncomputable def Hard.singles (h : Hard) (cs : List (ℕ × LaneCert)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun c _ ih => and (c.2.check (laneCode h.t c.1)) ih) cs

/-- The set of the numbers of the tables. -/
noncomputable def maskOf (cs : List (ℕ × LaneCert)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun c _ ih => Nat.lor (Nat.shiftLeft 1 c.1) ih) cs

theorem Hard.covers_of_singles {h : Hard} {cs : List (ℕ × LaneCert)} (H : h.singles cs = true) :
    h.Covers (maskOf cs) := by
  intro i hi M hM
  induction cs with
  | nil => simp [maskOf] at hi
  | cons c cs ih =>
    change and (c.2.check (laneCode h.t c.1)) (h.singles cs) = true at H
    change (Nat.lor (Nat.shiftLeft 1 c.1) (maskOf cs)).testBit i = true at hi
    rw [Bool.and_eq_true_iff] at H
    rw [testBit_lor, Bool.or_eq_true_iff] at hi
    rcases hi with hi | hi
    · have : i = c.1 := by
        rw [testBit_shl, Bool.and_eq_true_iff] at hi
        have h₁ := of_decide_eq_true hi.1
        have h₂ : (1 : ℕ).testBit (i - c.1) = true := hi.2
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h₂
        omega
      subst this
      exact LaneCert.good H.1 (tabFits_laneCode hM)
    · exact ih H.2 hi

/-- All machines that follow the table with code `T` are good. -/
def Known (T : ℕ) : Prop := ∀ M, TabFits (codeTab T) M → busyBeaverOnes_five_wanted.Good M

theorem Hard.covers_of_known {h : Hard} {i T : ℕ} (hT : Known T)
    (H : Nat.beq (laneCode h.t i) T = true) : h.Covers (Nat.shiftLeft 1 i) := by
  intro j hj M hM
  have : j = i := by
    rw [testBit_shl, Bool.and_eq_true_iff] at hj
    have h₁ := of_decide_eq_true hj.1
    have h₂ : (1 : ℕ).testBit (j - i) = true := hj.2
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h₂
    omega
  subst this
  exact hT M (Nat.eq_of_beq_eq_true H ▸ tabFits_laneCode hM)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
