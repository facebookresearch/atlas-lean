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
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Cycle
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import all CSLibExt.Computability.BusyBeaverOnesFive.Weights
import all CSLibExt.Computability.BusyBeaverOnesFive.Regular
import all CSLibExt.Computability.BusyBeaverOnesFive.Cells
import all CSLibExt.Computability.BusyBeaverOnesFive.Blocks
import all CSLibExt.Computability.BusyBeaverOnesFive.March
import all CSLibExt.Computability.BusyBeaverOnesFive.LaneCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.Cover
import all CSLibExt.Computability.BusyBeaverOnesFive.Finned
import all CSLibExt.Computability.BusyBeaverOnesFive.Shuttle
import all CSLibExt.Computability.BusyBeaverOnesFive.Hopper
import all CSLibExt.Computability.BusyBeaverOnesFive.Tally
import all CSLibExt.Computability.BusyBeaverOnesFive.Doubling
import all CSLibExt.Computability.BusyBeaverOnesFive.Fibonacci
import all CSLibExt.Computability.BusyBeaverOnesFive.Overflow
import all CSLibExt.Computability.BusyBeaverOnesFive.Overrun
import all CSLibExt.Computability.BusyBeaverOnesFive.Gray
import all CSLibExt.Computability.BusyBeaverOnesFive.GrayEpochs
import all CSLibExt.Computability.BusyBeaverOnesFive.Cascade
import all CSLibExt.Computability.BusyBeaverOnesFive.CascadeEnd
import Mathlib.Tactic

/-!
# Machines with a proof of their own

The search and the certificates that are found by a search leave a few machines that never halt for
special reasons. Up to the names of the states, the state in which they start and mirror images they
are the machines of the other files; a few more have certificates that are checked by the kernel.
The names of the theorems are the tables, one part for each state.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false
-- Lake builds several modules at once; check one certificate at a time to save memory.
set_option Elab.async false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

theorem fits_prog {T : ℕ} {M : Machine 5} (hM : TabFits (codeTab T) M) : (prog T).Fits M := by
  intro q a w d q' h
  rcases fits_digits hM q a with hlt | ⟨q₁, hq, hM⟩
  · simp only [prog, Nat.div_eq_of_lt hlt, ite_true] at h
    exact nomatch h
  · simp only [prog, hq, Nat.add_sub_cancel, Fin.ofNat_eq_cast, Fin.cast_val_eq_self,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hM

theorem tabFits_of_fits {T : ℕ} (hT : ∀ (q : Fin 5) (a : Bool), digits T (q.val + 1) a.toNat < 24)
    {M : Machine 5} (hM : (prog T).Fits M) : TabFits (codeTab T) M := by
  intro q a
  obtain ⟨h₁, h₂, h₃⟩ := codeTab_at T q a
  have h := hM q a
  have hI := hT q a
  rw [h₁, h₂, h₃]
  simp only [prog] at h
  generalize digits T (q.val + 1) a.toNat = I at *
  interval_cases I <;> first
    | exact .inl rfl
    | exact .inr ⟨0, rfl, h _ _ _ rfl⟩
    | exact .inr ⟨1, rfl, h _ _ _ rfl⟩
    | exact .inr ⟨2, rfl, h _ _ _ rfl⟩
    | exact .inr ⟨3, rfl, h _ _ _ rfl⟩
    | exact .inr ⟨4, rfl, h _ _ _ rfl⟩

theorem known_of_cycle {T : ℕ} {m : Bool} {N a j n : ℕ}
    (h : (LaneCert.cycle m N a j n).check T = true) : Known T := fun _ hM => LaneCert.good h hM

theorem known_of_program {T : ℕ} {P : Program} (hP : ∀ q a, P q a = prog T q a)
    (h : ∀ M, P.Fits M → ¬ Halts M) : Known T := fun M hM =>
  good_of_not_halts (h M (by rw [show P = prog T from funext₂ hP]; exact fits_prog hM))

theorem known_of_change {T : ℕ} {P : Program} (e : Equiv.Perm (Fin 5)) (m : Bool) {q₀ : Fin 5}
    (he : e q₀ = 0) (hP : ∀ q a, P.change e m q a = prog T q a)
    (h : ∀ M, P.Fits M → ¬ HaltsIn M q₀) : Known T := fun M hM =>
  good_of_not_halts (not_halts_of_change e m (P := P)
    (by rw [show P.change e m = prog T from funext₂ hP]; exact fits_prog hM) he h)

/-! ### Machines of the other files -/

theorem known.«1RB1LA_0LC0RE_---1LD_1LA0LC_1RA1RE» : Known 836971925673782272 :=
  known_of_program (P := finned₁) (by decide +kernel) fun _ hM => not_halts_finned₁ hM

theorem known.«1RB1RA_1LC0LC_0LE0RD_0RA1LB_1LD---» : Known 19464195201543168 :=
  known_of_program (P := doubler) (by decide +kernel) fun _ hM => (not_halts_doubler hM).1

theorem known.«1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC» : Known 540738211632753664 :=
  known_of_program (P := cascade) (by decide +kernel) fun _ hM => cascade.not_halts hM

theorem known.«1RB0RA_0LC1RA_1RE1LD_1LC0LD_---0RB» : Known 360865822853508096 :=
  known_of_program (P := fibonacci) (by decide +kernel) fun _ hM => fibonacci.never_halts hM

theorem known.«1RB1RA_1RC1LB_0LD0RA_1RA1LE_---0LD» : Known 577207544354941952 :=
  known_of_program (P := finned₃) (by decide +kernel) fun _ hM => not_halts_finned₃ hM

theorem known.«1RB1RA_1LC0LD_---1LD_1RE1LE_0RA0LB» : Known 295750520840367104 :=
  known_of_program (P := hopper) (by decide +kernel) fun _ hM =>
    hopper.rounds 2 (q₀ := 0) (.of 140 rfl) hM

theorem known.«1RB0LE_1RC1RB_1RD1LC_0LE0RB_---1LA» : Known 180518286511451136 :=
  known_of_program (P := finned₄) (by decide +kernel) fun _ hM => not_halts_finned₄ hM

theorem known.«1RB---_0LC1RE_0LD1LC_1RA1LB_0RB0RA» : Known 227756601753218048 :=
  known_of_program (P := gray) (by decide +kernel) fun _ hM => gray.not_halts hM

theorem known.«1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0LA» : Known 149767933397478400 :=
  known_of_program (P := overflow₁) (by decide +kernel) fun _ hM => not_halts_overflow₁ hM

theorem known.«1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RA» : Known 257854324454370304 :=
  known_of_program (P := overflow₂) (by decide +kernel) fun _ hM => not_halts_overflow₂ hM

theorem known.«1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RE» : Known 834315076757793792 :=
  known_of_program (P := overflow₃) (by decide +kernel) fun _ hM => overflow₃.not_halts hM

theorem known.«1RB1RE_1LC1RB_0RA0LD_1LB1LD_---0RA» : Known 216781368625703936 :=
  known_of_program (P := finned₅) (by decide +kernel) fun _ hM => not_halts_finned₅ hM

theorem known.«1RB1LA_0LC0RE_---1LD_1RA0LC_1RA1RE» : Known 836974124697037824 :=
  known_of_program (P := finned₂) (by decide +kernel) fun _ hM => not_halts_finned₂ hM

theorem known.«1RB1LC_1LA1RB_1LD0LA_1RE0RD_---0RB» : Known 360946733722020864 :=
  known_of_program (P := tally) (by decide +kernel) fun _ hM => tally.never_halts hM

theorem known.«1RB0RE_0RC0RA_1LD---_1LA0LB_1RA0LC» : Known 440513854580665344 :=
  known_of_program (P := shuttle) (by decide +kernel) fun _ hM => not_halts_shuttle hM

theorem known.«1RB---_0LC1RD_1LD1LC_1RE0RE_0RA0LB» : Known 295785586126498816 :=
  known_of_change (P := doubler) ⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩ true
    rfl (by decide +kernel) fun _ hM => (not_halts_doubler hM).2.2

theorem known.«1RB---_1RC1LB_1LD1RE_1LB0LD_1RA0RC» : Known 512858112016788480 :=
  known_of_change (P := overrun) (.refl _) true
    rfl (by decide +kernel) fun _ hM => overrun.not_halts₀ hM

theorem known.«1RB1LB_0RC0LD_1RD1RC_1LE0LA_---1LA» : Known 180308348676385792 :=
  known_of_change (P := hopper) ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩ false
    rfl (by decide +kernel) fun _ hM =>
    hopper.rounds 1 (q₀ := 3) (.of 50 rfl) hM

theorem known.«1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LC---» : Known 14801047138118656 :=
  known_of_change (P := overrun) ⟨![4, 2, 0, 1, 3], ![2, 3, 1, 4, 0], by decide, by decide⟩ false
    rfl (by decide +kernel) fun _ hM => overrun.not_halts₂ hM

theorem known.«1RB0RB_0RC0LD_1RD---_0LE1RA_1LA1LE» : Known 762502538722618368 :=
  known_of_change (P := doubler) ⟨![4, 0, 1, 3, 2], ![1, 2, 4, 3, 0], by decide, by decide⟩ true
    rfl (by decide +kernel) fun _ hM => (not_halts_doubler hM).2.1

/-! ### Long cycles -/

theorem known.«1RB---_1LC0LE_1RD0LB_0RD1RA_0LC0RA» : Known 229949958773550080 :=
  known_of_cycle (m := true) (N := 21) (a := 131092) (j := 74) (n := 91994)
    (by decide +kernel)

theorem known.«1RB0RE_1LC0RA_0LC1LD_1LA---_0RB0LD» : Known 587725846146132992 :=
  known_of_cycle (m := false) (N := 24) (a := 131490) (j := 74) (n := 91994)
    (by decide +kernel)

/-! ### Weighted automata -/

theorem known.«1RB1LC_1LC1RA_0LE0LD_0RA1RD_---0LC» : Known 433021235846622208 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 71) (fuel := 69)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨3, 0, 2, 0, 1, 0⟩, ⟨3, 1, 1, 0, 1, 0⟩, ⟨4, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 0, 4, 1, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩, ⟨2, 0, 1, 1, 1, 0⟩,
      ⟨2, 0, 1, 1, 2, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB0RC_1LC0LE_0LD0LB_1RA---_1LB0RD» : Known 658659434827295744 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 78) (fuel := 280)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨3, 1, 2, 1, 1, 2⟩, ⟨50, 0, 50, 0, 2, 3⟩, ⟨16, 1, 4, 0, 2, 0⟩,
      ⟨6, 0, 5, 1, 2, 0⟩, ⟨10, 1, 9, 1, 3, 0⟩, ⟨50, 0, 7, 0, 2, 0⟩, ⟨29, 0, 8, 1, 2, 0⟩,
      ⟨50, 0, 50, 0, 3, 0⟩, ⟨50, 0, 50, 0, 4, 0⟩, ⟨50, 0, 11, 0, 4, 0⟩, ⟨13, 0, 12, 1, 4, 0⟩,
      ⟨50, 0, 50, 0, 5, 0⟩, ⟨50, 0, 14, 0, 4, 0⟩, ⟨32, 0, 15, 1, 4, 0⟩, ⟨50, 0, 50, 0, 5, 0⟩,
      ⟨24, 1, 17, 1, 3, 0⟩, ⟨18, 1, 19, 1, 4, 0⟩, ⟨50, 0, 50, 0, 5, 0⟩, ⟨21, 1, 20, 1, 5, 0⟩,
      ⟨50, 0, 50, 0, 6, 0⟩, ⟨50, 0, 22, 0, 6, 0⟩, ⟨35, 0, 23, 1, 6, 0⟩, ⟨50, 0, 50, 0, 7, 0⟩,
      ⟨3, 1, 25, 1, 4, 0⟩, ⟨26, 1, 27, 1, 5, 0⟩, ⟨50, 0, 50, 0, 6, 0⟩, ⟨41, 1, 28, 1, 6, 0⟩,
      ⟨50, 0, 50, 0, 7, 0⟩, ⟨50, 0, 30, 0, 2, 0⟩, ⟨3, 0, 31, 1, 2, 0⟩, ⟨50, 0, 50, 0, 3, 0⟩,
      ⟨50, 0, 33, 0, 4, 0⟩, ⟨10, 0, 34, 1, 4, 0⟩, ⟨50, 0, 50, 0, 5, 0⟩, ⟨50, 0, 36, 0, 6, 0⟩,
      ⟨38, 0, 37, 1, 6, 0⟩, ⟨50, 0, 50, 0, 7, 0⟩, ⟨50, 0, 39, 0, 6, 0⟩, ⟨21, 0, 40, 1, 6, 0⟩,
      ⟨50, 0, 50, 0, 7, 0⟩, ⟨50, 0, 42, 0, 7, 0⟩, ⟨44, 0, 43, 1, 7, 0⟩, ⟨50, 0, 50, 0, 8, 0⟩,
      ⟨50, 0, 45, 0, 7, 0⟩, ⟨47, 0, 46, 1, 7, 0⟩, ⟨50, 0, 50, 0, 8, 0⟩, ⟨50, 0, 48, 0, 7, 0⟩,
      ⟨41, 0, 49, 1, 7, 0⟩, ⟨50, 0, 50, 0, 8, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 16, 1, 1, 2⟩, ⟨5, 1, 3, 1, 2, 3⟩, ⟨4, 1, 87, 0, 3, 4⟩,
      ⟨37, 1, 32, 0, 4, 5⟩, ⟨15, 1, 6, 1, 3, 4⟩, ⟨7, 1, 87, 0, 4, 5⟩, ⟨14, 1, 8, 1, 5, 6⟩,
      ⟨9, 0, 87, 0, 6, 7⟩, ⟨42, 1, 10, 0, 6, 7⟩, ⟨13, 0, 11, 1, 6, 7⟩, ⟨12, 1, 87, 0, 7, 8⟩,
      ⟨87, 0, 87, 0, 8, 9⟩, ⟨41, 1, 38, 0, 6, 7⟩, ⟨87, 0, 87, 0, 6, 7⟩, ⟨87, 0, 87, 0, 4, 5⟩,
      ⟨17, 1, 24, 1, 2, 0⟩, ⟨18, 1, 87, 0, 3, 0⟩, ⟨23, 1, 19, 1, 4, 0⟩, ⟨20, 1, 87, 0, 5, 0⟩,
      ⟨49, 1, 21, 1, 6, 0⟩, ⟨22, 0, 87, 0, 7, 0⟩, ⟨48, 1, 43, 0, 7, 0⟩, ⟨87, 0, 87, 0, 5, 0⟩,
      ⟨25, 1, 29, 1, 3, 0⟩, ⟨26, 1, 87, 0, 4, 0⟩, ⟨58, 1, 27, 1, 5, 0⟩, ⟨28, 1, 87, 0, 6, 0⟩,
      ⟨57, 1, 50, 1, 7, 0⟩, ⟨30, 1, 16, 1, 4, 0⟩, ⟨31, 1, 67, 1, 5, 0⟩, ⟨66, 1, 59, 1, 6, 0⟩,
      ⟨33, 0, 87, 0, 4, 5⟩, ⟨36, 1, 34, 0, 4, 5⟩, ⟨35, 0, 87, 0, 4, 5⟩, ⟨76, 1, 75, 0, 4, 5⟩,
      ⟨87, 0, 87, 0, 5, 6⟩, ⟨87, 0, 87, 0, 5, 6⟩, ⟨39, 0, 87, 0, 6, 7⟩, ⟨40, 1, 8, 0, 6, 7⟩,
      ⟨87, 0, 87, 0, 7, 8⟩, ⟨87, 0, 87, 0, 7, 8⟩, ⟨87, 0, 87, 0, 7, 8⟩, ⟨44, 0, 87, 0, 7, 0⟩,
      ⟨47, 1, 45, 0, 7, 0⟩, ⟨46, 0, 87, 0, 7, 0⟩, ⟨77, 1, 21, 0, 7, 0⟩, ⟨87, 0, 87, 0, 8, 0⟩,
      ⟨87, 0, 87, 0, 8, 0⟩, ⟨87, 0, 87, 0, 7, 0⟩, ⟨51, 0, 87, 0, 8, 0⟩, ⟨56, 1, 52, 0, 8, 0⟩,
      ⟨53, 0, 87, 0, 8, 0⟩, ⟨79, 1, 54, 0, 8, 0⟩, ⟨55, 0, 87, 0, 8, 0⟩, ⟨78, 1, 50, 0, 8, 0⟩,
      ⟨87, 0, 87, 0, 9, 0⟩, ⟨87, 0, 87, 0, 8, 0⟩, ⟨87, 0, 87, 0, 6, 0⟩, ⟨60, 1, 87, 0, 7, 0⟩,
      ⟨65, 1, 61, 1, 8, 0⟩, ⟨62, 0, 87, 0, 9, 0⟩, ⟨84, 1, 63, 0, 9, 0⟩, ⟨64, 0, 87, 0, 9, 0⟩,
      ⟨83, 1, 80, 0, 9, 0⟩, ⟨87, 0, 87, 0, 9, 0⟩, ⟨87, 0, 87, 0, 7, 0⟩, ⟨68, 1, 87, 0, 6, 0⟩,
      ⟨74, 1, 69, 0, 7, 0⟩, ⟨70, 0, 87, 0, 7, 0⟩, ⟨73, 1, 71, 0, 7, 0⟩, ⟨72, 0, 87, 0, 7, 0⟩,
      ⟨86, 1, 85, 0, 7, 0⟩, ⟨87, 0, 87, 0, 8, 0⟩, ⟨87, 0, 87, 0, 8, 0⟩, ⟨4, 0, 87, 0, 4, 5⟩,
      ⟨87, 0, 87, 0, 5, 6⟩, ⟨87, 0, 87, 0, 8, 0⟩, ⟨87, 0, 87, 0, 9, 0⟩, ⟨87, 0, 87, 0, 9, 0⟩,
      ⟨81, 0, 87, 0, 9, 0⟩, ⟨82, 1, 61, 0, 9, 0⟩, ⟨87, 0, 87, 0, 10, 0⟩, ⟨87, 0, 87, 0, 10, 0⟩,
      ⟨87, 0, 87, 0, 10, 0⟩, ⟨68, 0, 87, 0, 7, 0⟩, ⟨87, 0, 87, 0, 8, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB1LC_1LB1RA_0LE0LD_0RA1RD_---0LC» : Known 433021235842427904 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 71) (fuel := 79)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨3, 0, 2, 0, 1, 0⟩, ⟨3, 1, 1, 0, 1, 0⟩, ⟨4, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 0, 4, 1, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩, ⟨2, 0, 1, 1, 1, 0⟩,
      ⟨2, 0, 1, 1, 2, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB0LD_1RC0RA_0RD0RB_1LE---_1LB0LC» : Known 442502116275661824 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 79) (fuel := 719)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨4, 1, 2, 1, 1, 2⟩, ⟨3, 1, 19, 1, 2, 0⟩, ⟨16, 1, 100, 0, 3, 0⟩,
      ⟨5, 1, 22, 1, 2, 3⟩, ⟨15, 1, 6, 1, 3, 4⟩, ⟨7, 1, 100, 0, 4, 5⟩, ⟨29, 1, 8, 1, 5, 6⟩,
      ⟨14, 0, 9, 1, 6, 7⟩, ⟨10, 1, 100, 0, 7, 8⟩, ⟨13, 1, 11, 1, 8, 9⟩, ⟨12, 1, 100, 0, 9, 10⟩,
      ⟨100, 0, 100, 0, 10, 11⟩, ⟨100, 0, 100, 0, 9, 10⟩, ⟨44, 1, 27, 0, 6, 7⟩,
      ⟨100, 0, 100, 0, 4, 5⟩, ⟨32, 1, 17, 1, 4, 0⟩, ⟨18, 1, 100, 0, 5, 0⟩, ⟨50, 1, 30, 1, 6, 0⟩,
      ⟨20, 1, 35, 1, 3, 0⟩, ⟨21, 1, 62, 1, 4, 0⟩, ⟨56, 1, 33, 1, 5, 0⟩, ⟨23, 1, 100, 0, 3, 4⟩,
      ⟨26, 1, 24, 0, 4, 5⟩, ⟨25, 0, 100, 0, 4, 5⟩, ⟨40, 1, 38, 0, 4, 5⟩, ⟨100, 0, 100, 0, 5, 6⟩,
      ⟨28, 0, 100, 0, 6, 7⟩, ⟨43, 1, 41, 0, 6, 7⟩, ⟨100, 0, 100, 0, 6, 7⟩, ⟨31, 0, 100, 0, 7, 0⟩,
      ⟨49, 1, 45, 0, 7, 0⟩, ⟨100, 0, 100, 0, 5, 0⟩, ⟨34, 1, 100, 0, 6, 0⟩, ⟨55, 1, 51, 1, 7, 0⟩,
      ⟨36, 1, 2, 1, 4, 0⟩, ⟨37, 1, 80, 1, 5, 0⟩, ⟨61, 1, 57, 1, 6, 0⟩, ⟨39, 0, 100, 0, 4, 5⟩,
      ⟨71, 1, 70, 0, 4, 5⟩, ⟨100, 0, 100, 0, 5, 6⟩, ⟨42, 0, 100, 0, 6, 7⟩, ⟨72, 1, 8, 0, 6, 7⟩,
      ⟨100, 0, 100, 0, 7, 8⟩, ⟨100, 0, 100, 0, 7, 8⟩, ⟨46, 0, 100, 0, 7, 0⟩, ⟨73, 1, 47, 0, 7, 0⟩,
      ⟨48, 0, 100, 0, 7, 0⟩, ⟨88, 1, 30, 0, 7, 0⟩, ⟨100, 0, 100, 0, 8, 0⟩, ⟨100, 0, 100, 0, 7, 0⟩,
      ⟨52, 0, 100, 0, 8, 0⟩, ⟨76, 1, 53, 0, 8, 0⟩, ⟨54, 0, 100, 0, 8, 0⟩, ⟨90, 1, 74, 0, 8, 0⟩,
      ⟨100, 0, 100, 0, 8, 0⟩, ⟨100, 0, 100, 0, 6, 0⟩, ⟨58, 1, 100, 0, 7, 0⟩, ⟨79, 1, 59, 1, 8, 0⟩,
      ⟨60, 0, 100, 0, 9, 0⟩, ⟨94, 1, 77, 0, 9, 0⟩, ⟨100, 0, 100, 0, 7, 0⟩, ⟨63, 1, 100, 0, 5, 0⟩,
      ⟨69, 1, 64, 0, 6, 0⟩, ⟨65, 0, 100, 0, 6, 0⟩, ⟨68, 1, 66, 0, 6, 0⟩, ⟨67, 0, 100, 0, 6, 0⟩,
      ⟨96, 1, 95, 0, 6, 0⟩, ⟨100, 0, 100, 0, 7, 0⟩, ⟨100, 0, 100, 0, 7, 0⟩, ⟨23, 0, 100, 0, 4, 5⟩,
      ⟨100, 0, 100, 0, 5, 6⟩, ⟨100, 0, 100, 0, 7, 8⟩, ⟨100, 0, 100, 0, 8, 0⟩,
      ⟨75, 0, 100, 0, 8, 0⟩, ⟨89, 1, 51, 0, 8, 0⟩, ⟨100, 0, 100, 0, 9, 0⟩, ⟨78, 0, 100, 0, 9, 0⟩,
      ⟨93, 1, 91, 0, 9, 0⟩, ⟨100, 0, 100, 0, 9, 0⟩, ⟨81, 1, 100, 0, 6, 0⟩, ⟨87, 1, 82, 0, 7, 0⟩,
      ⟨83, 0, 100, 0, 7, 0⟩, ⟨86, 1, 84, 0, 7, 0⟩, ⟨85, 0, 100, 0, 7, 0⟩, ⟨99, 1, 98, 0, 7, 0⟩,
      ⟨100, 0, 100, 0, 8, 0⟩, ⟨100, 0, 100, 0, 8, 0⟩, ⟨100, 0, 100, 0, 8, 0⟩,
      ⟨100, 0, 100, 0, 9, 0⟩, ⟨100, 0, 100, 0, 9, 0⟩, ⟨92, 0, 100, 0, 9, 0⟩, ⟨97, 1, 59, 0, 9, 0⟩,
      ⟨100, 0, 100, 0, 10, 0⟩, ⟨100, 0, 100, 0, 10, 0⟩, ⟨63, 0, 100, 0, 6, 0⟩,
      ⟨100, 0, 100, 0, 7, 0⟩, ⟨100, 0, 100, 0, 10, 0⟩, ⟨81, 0, 100, 0, 7, 0⟩,
      ⟨100, 0, 100, 0, 8, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨3, 1, 2, 1, 1, 2⟩, ⟨156, 0, 156, 0, 2, 3⟩, ⟨8, 1, 4, 1, 2, 3⟩,
      ⟨5, 1, 6, 1, 3, 4⟩, ⟨21, 1, 14, 1, 4, 5⟩, ⟨32, 1, 7, 1, 4, 5⟩, ⟨156, 0, 156, 0, 5, 6⟩,
      ⟨48, 1, 9, 1, 3, 0⟩, ⟨11, 1, 10, 1, 4, 0⟩, ⟨42, 1, 41, 1, 5, 0⟩, ⟨156, 0, 12, 1, 5, 0⟩,
      ⟨61, 0, 13, 1, 6, 0⟩, ⟨156, 0, 156, 0, 7, 0⟩, ⟨15, 1, 16, 1, 5, 6⟩, ⟨156, 0, 156, 0, 6, 7⟩,
      ⟨18, 1, 17, 1, 6, 7⟩, ⟨156, 0, 156, 0, 7, 8⟩, ⟨156, 0, 19, 1, 7, 8⟩, ⟨68, 1, 20, 1, 8, 9⟩,
      ⟨156, 0, 156, 0, 9, 10⟩, ⟨26, 1, 22, 1, 5, 0⟩, ⟨23, 1, 24, 1, 6, 0⟩, ⟨156, 0, 156, 0, 7, 0⟩,
      ⟨77, 1, 25, 1, 7, 0⟩, ⟨156, 0, 156, 0, 8, 0⟩, ⟨93, 1, 27, 1, 6, 0⟩, ⟨29, 1, 28, 1, 7, 0⟩,
      ⟨87, 1, 86, 1, 8, 0⟩, ⟨156, 0, 30, 1, 8, 0⟩, ⟨31, 0, 101, 1, 9, 0⟩, ⟨156, 0, 102, 0, 9, 0⟩,
      ⟨156, 0, 33, 1, 5, 6⟩, ⟨35, 1, 34, 1, 6, 7⟩, ⟨156, 0, 156, 0, 7, 8⟩, ⟨156, 0, 36, 0, 7, 8⟩,
      ⟨38, 0, 37, 1, 7, 8⟩, ⟨156, 0, 156, 0, 8, 9⟩, ⟨156, 0, 39, 0, 7, 8⟩, ⟨108, 0, 40, 1, 7, 8⟩,
      ⟨156, 0, 156, 0, 8, 9⟩, ⟨156, 0, 156, 0, 6, 0⟩, ⟨156, 0, 43, 1, 6, 0⟩, ⟨45, 1, 44, 1, 7, 0⟩,
      ⟨156, 0, 156, 0, 8, 0⟩, ⟨156, 0, 46, 0, 8, 0⟩, ⟨111, 0, 47, 1, 8, 0⟩, ⟨156, 0, 156, 0, 9, 0⟩,
      ⟨56, 1, 49, 1, 4, 0⟩, ⟨50, 1, 51, 1, 5, 0⟩, ⟨156, 0, 156, 0, 6, 0⟩, ⟨53, 1, 52, 1, 6, 0⟩,
      ⟨156, 0, 156, 0, 7, 0⟩, ⟨156, 0, 54, 1, 7, 0⟩, ⟨117, 1, 55, 1, 8, 0⟩, ⟨156, 0, 156, 0, 9, 0⟩,
      ⟨8, 1, 57, 1, 5, 0⟩, ⟨58, 1, 59, 1, 6, 0⟩, ⟨156, 0, 156, 0, 7, 0⟩, ⟨126, 1, 60, 1, 7, 0⟩,
      ⟨156, 0, 156, 0, 8, 0⟩, ⟨156, 0, 62, 0, 6, 0⟩, ⟨64, 0, 63, 1, 6, 0⟩, ⟨156, 0, 156, 0, 7, 0⟩,
      ⟨156, 0, 65, 0, 6, 0⟩, ⟨67, 0, 66, 1, 6, 0⟩, ⟨156, 0, 156, 0, 7, 0⟩, ⟨156, 0, 12, 0, 6, 0⟩,
      ⟨156, 0, 69, 0, 9, 10⟩, ⟨71, 0, 70, 1, 9, 10⟩, ⟨156, 0, 156, 0, 10, 11⟩,
      ⟨156, 0, 72, 0, 9, 10⟩, ⟨74, 0, 73, 1, 9, 10⟩, ⟨156, 0, 156, 0, 10, 11⟩,
      ⟨156, 0, 75, 0, 9, 10⟩, ⟨68, 0, 76, 1, 9, 10⟩, ⟨156, 0, 156, 0, 10, 11⟩,
      ⟨156, 0, 78, 1, 8, 0⟩, ⟨80, 1, 79, 1, 9, 0⟩, ⟨156, 0, 156, 0, 10, 0⟩, ⟨156, 0, 81, 0, 10, 0⟩,
      ⟨83, 0, 82, 1, 10, 0⟩, ⟨156, 0, 156, 0, 11, 0⟩, ⟨156, 0, 84, 0, 10, 0⟩,
      ⟨135, 0, 85, 1, 10, 0⟩, ⟨156, 0, 156, 0, 11, 0⟩, ⟨156, 0, 156, 0, 9, 0⟩,
      ⟨156, 0, 88, 1, 9, 0⟩, ⟨90, 1, 89, 1, 10, 0⟩, ⟨156, 0, 156, 0, 11, 0⟩,
      ⟨156, 0, 91, 0, 11, 0⟩, ⟨138, 0, 92, 1, 11, 0⟩, ⟨156, 0, 156, 0, 12, 0⟩,
      ⟨21, 1, 94, 1, 7, 0⟩, ⟨95, 1, 96, 1, 8, 0⟩, ⟨156, 0, 156, 0, 9, 0⟩, ⟨98, 1, 97, 1, 9, 0⟩,
      ⟨156, 0, 156, 0, 10, 0⟩, ⟨156, 0, 99, 1, 10, 0⟩, ⟨144, 1, 100, 1, 11, 0⟩,
      ⟨156, 0, 156, 0, 12, 0⟩, ⟨156, 0, 156, 0, 10, 0⟩, ⟨104, 0, 103, 1, 9, 0⟩,
      ⟨156, 0, 156, 0, 10, 0⟩, ⟨156, 0, 105, 0, 9, 0⟩, ⟨107, 0, 106, 1, 9, 0⟩,
      ⟨156, 0, 156, 0, 10, 0⟩, ⟨156, 0, 30, 0, 9, 0⟩, ⟨156, 0, 109, 0, 7, 8⟩,
      ⟨35, 0, 110, 1, 7, 8⟩, ⟨156, 0, 156, 0, 8, 9⟩, ⟨156, 0, 112, 0, 8, 0⟩,
      ⟨114, 0, 113, 1, 8, 0⟩, ⟨156, 0, 156, 0, 9, 0⟩, ⟨156, 0, 115, 0, 8, 0⟩,
      ⟨45, 0, 116, 1, 8, 0⟩, ⟨156, 0, 156, 0, 9, 0⟩, ⟨156, 0, 118, 0, 9, 0⟩,
      ⟨120, 0, 119, 1, 9, 0⟩, ⟨156, 0, 156, 0, 10, 0⟩, ⟨156, 0, 121, 0, 9, 0⟩,
      ⟨123, 0, 122, 1, 9, 0⟩, ⟨156, 0, 156, 0, 10, 0⟩, ⟨156, 0, 124, 0, 9, 0⟩,
      ⟨117, 0, 125, 1, 9, 0⟩, ⟨156, 0, 156, 0, 10, 0⟩, ⟨156, 0, 127, 1, 8, 0⟩,
      ⟨129, 1, 128, 1, 9, 0⟩, ⟨156, 0, 156, 0, 10, 0⟩, ⟨156, 0, 130, 0, 10, 0⟩,
      ⟨132, 0, 131, 1, 10, 0⟩, ⟨156, 0, 156, 0, 11, 0⟩, ⟨156, 0, 133, 0, 10, 0⟩,
      ⟨153, 0, 134, 1, 10, 0⟩, ⟨156, 0, 156, 0, 11, 0⟩, ⟨156, 0, 136, 0, 10, 0⟩,
      ⟨80, 0, 137, 1, 10, 0⟩, ⟨156, 0, 156, 0, 11, 0⟩, ⟨156, 0, 139, 0, 11, 0⟩,
      ⟨141, 0, 140, 1, 11, 0⟩, ⟨156, 0, 156, 0, 12, 0⟩, ⟨156, 0, 142, 0, 11, 0⟩,
      ⟨90, 0, 143, 1, 11, 0⟩, ⟨156, 0, 156, 0, 12, 0⟩, ⟨156, 0, 145, 0, 12, 0⟩,
      ⟨147, 0, 146, 1, 12, 0⟩, ⟨156, 0, 156, 0, 13, 0⟩, ⟨156, 0, 148, 0, 12, 0⟩,
      ⟨150, 0, 149, 1, 12, 0⟩, ⟨156, 0, 156, 0, 13, 0⟩, ⟨156, 0, 151, 0, 12, 0⟩,
      ⟨144, 0, 152, 1, 12, 0⟩, ⟨156, 0, 156, 0, 13, 0⟩, ⟨156, 0, 154, 0, 10, 0⟩,
      ⟨129, 0, 155, 1, 10, 0⟩, ⟨156, 0, 156, 0, 11, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB1RE_1LC1LB_0RD0LC_1LE---_0RA1RA» : Known 258980500278586368 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 71) (fuel := 37)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 0, 3, 0, 1, 0⟩, ⟨4, 0, 1, 1, 1, 0⟩, ⟨5, 0, 1, 0, 1, 0⟩,
      ⟨2, 0, 3, 0, 1, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB1RA_1LC1LB_0RD0LC_1RE---_0RA1LA» : Known 186925105263389696 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 72) (fuel := 36)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 4, 0, 1, 0⟩, ⟨3, 0, 1, 0, 2, 0⟩, ⟨2, 0, 5, 0, 2, 0⟩,
      ⟨5, 0, 1, 0, 1, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB1RA_1LC1LB_0RD0LC_1RE---_0RA1RA» : Known 258982699301317632 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 72) (fuel := 35)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 4, 0, 1, 0⟩, ⟨3, 0, 1, 0, 2, 0⟩, ⟨2, 0, 5, 0, 2, 0⟩,
      ⟨5, 0, 1, 0, 1, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB1RE_1LC1LB_0RD0LC_1RE---_0RA1RA» : Known 258982699301841920 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 72) (fuel := 32)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 4, 0, 1, 0⟩, ⟨3, 0, 1, 0, 2, 0⟩, ⟨2, 0, 5, 0, 2, 0⟩,
      ⟨5, 0, 1, 0, 1, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB1RA_1LC1LE_0RD0LC_1RE---_0RA1LB» : Known 331040293741898752 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 72) (fuel := 40)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 3, 0, 1, 0⟩, ⟨4, 0, 1, 0, 2, 0⟩, ⟨5, 0, 1, 0, 1, 0⟩,
      ⟨2, 0, 5, 0, 2, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB1RA_1LC1LB_0RD0LC_1RE---_0RA1LE» : Known 763385857566813184 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 72) (fuel := 40)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 3, 0, 1, 0⟩, ⟨4, 0, 1, 0, 2, 0⟩, ⟨5, 0, 1, 0, 1, 0⟩,
      ⟨2, 0, 5, 0, 2, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB---_0RC1LB_1RD1RC_1LE1LD_0RA0LE» : Known 727953100003879936 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 71) (fuel := 33)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 3, 0, 1, 0⟩, ⟨4, 0, 1, 0, 2, 0⟩, ⟨5, 0, 1, 0, 1, 0⟩,
      ⟨2, 0, 5, 0, 2, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB---_0RC1LC_1RD1RC_1LE1LD_0RA0LE» : Known 727953100138097664 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 71) (fuel := 31)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 4, 0, 1, 0⟩, ⟨3, 0, 1, 0, 2, 0⟩, ⟨2, 0, 5, 0, 2, 0⟩,
      ⟨5, 0, 1, 0, 1, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB---_0RC1RC_1RD1RB_1LE1LD_0RA0LE» : Known 727952962766253056 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 71) (fuel := 28)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 4, 0, 1, 0⟩, ⟨3, 0, 1, 0, 2, 0⟩, ⟨2, 0, 5, 0, 2, 0⟩,
      ⟨5, 0, 1, 0, 1, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB---_0RC1RC_1RD1RC_1LE1LD_0RA0LE» : Known 727953100205206528 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 71) (fuel := 31)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 4, 0, 1, 0⟩, ⟨3, 0, 1, 0, 2, 0⟩, ⟨2, 0, 5, 0, 2, 0⟩,
      ⟨5, 0, 1, 0, 1, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB---_0RC1LD_1RD1RC_1LE1LB_0RA0LE» : Known 727671625295604736 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 71) (fuel := 33)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 3, 0, 1, 0⟩, ⟨4, 0, 1, 0, 2, 0⟩, ⟨5, 0, 1, 0, 1, 0⟩,
      ⟨2, 0, 5, 0, 2, 0⟩])
    (by decide +kernel) (fits_prog hM)

theorem known.«1RB---_0LC1LC_1LD1LB_1RE1RD_0LA0RE» : Known 797831253821762560 := fun _ hM =>
  good_of_not_halts <| not_halts_of_weightsCheck (K := 73) (fuel := 50)
    (A := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 3, 1, 1, 2⟩, ⟨4, 1, 8, 1, 2, 0⟩, ⟨9, 0, 7, 0, 2, 0⟩,
      ⟨5, 0, 6, 1, 3, 0⟩, ⟨4, 0, 8, 0, 3, 0⟩, ⟨9, 0, 9, 0, 4, 0⟩, ⟨2, 0, 3, 0, 2, 0⟩,
      ⟨2, 0, 3, 0, 3, 0⟩])
    (B := [⟨0, 0, 1, 1, 0, 1⟩, ⟨2, 1, 2, 0, 1, 0⟩, ⟨3, 0, 1, 0, 1, 0⟩])
    (by decide +kernel) (fits_prog hM)

/-! ### Automata -/

/-- An automaton for three of the machines below. -/
def automaton₁ : List (ℕ × ℕ) :=
  [(0, 1), (6, 2), (4, 3), (10, 2), (8, 5), (4, 3), (11, 7), (11, 11), (11, 9), (11, 11), (11, 9),
    (11, 11)]

/-- An automaton for one of the machines below. -/
def automaton₂ : List (ℕ × ℕ) :=
  [(0, 1), (9, 2), (4, 3), (8, 2), (6, 5), (4, 3), (11, 7), (11, 11), (11, 7), (11, 10), (11, 11),
    (11, 11)]

theorem known.«1RB0LD_1RC0RE_1RD---_1LE1LA_1RA1LE» : Known 764685069506325504 :=
  known_of_change (P := prog 834563429281375232) (.refl _) true rfl (by decide +kernel) fun _ hM =>
    not_halts_of_regularCheck (ds := automaton₁) (r := 13) (by decide +kernel)
      (tabFits_of_fits (by decide +kernel) hM)

theorem known.«1RB---_1LC1LD_1RD1LC_1RE0LB_1RA0RC» : Known 512591689019304960 :=
  known_of_change (P := prog 438350531529810944) (.refl _) true rfl (by decide +kernel) fun _ hM =>
    not_halts_of_regularCheck (ds := automaton₁) (r := 13) (by decide +kernel)
      (tabFits_of_fits (by decide +kernel) hM)

theorem known.«1RB1RC_1LC1RB_1LD0RA_1LE0LB_1LA---» : Known 5934289050381312 := fun _ hM =>
  good_of_not_halts <| not_halts_of_regularCheck (ds := automaton₂) (r := 13) (by decide +kernel) hM

theorem known.«1RB0RD_1RC---_1LD1LE_1RE1LD_1RA0LC» : Known 440851026492861440 :=
  known_of_change (P := prog 510725061302821888) (.refl _) true rfl (by decide +kernel) fun _ hM =>
    not_halts_of_regularCheck (ds := automaton₁) (r := 13) (by decide +kernel)
      (tabFits_of_fits (by decide +kernel) hM)

theorem known.«1RB1LA_1RC0LE_1RD0RA_1RE---_1LA1LB» : Known 329914188718844928 :=
  known_of_change (P := prog 404221312745317376) (.refl _) true rfl (by decide +kernel) fun _ hM =>
    not_halts_of_regularCheck (ds := automaton₁) (r := 13) (by decide +kernel)
      (tabFits_of_fits (by decide +kernel) hM)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
