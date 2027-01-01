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
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import Mathlib.Tactic

/-!
# A machine that rebuilds a block of cells `10` in steps of three

The number of blocks `10` grows from `n` to `n + 1` and then to `n + 3`; the machine never halts
because the number is two more than a multiple of three at the start of each round.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- `1RB0RE_0RC0RA_1LD---_1LA0LB_1RA0LC` -/
def shuttle : Program := Ten.at ⟨some (true, true, 1), some (false, true, 4),
  some (false, true, 2), some (false, true, 0), some (true, false, 3), none,
  some (true, false, 0), some (false, false, 1), some (true, true, 0), some (false, false, 2)⟩

namespace shuttle

/-- The head is at the left of `b` blocks `10`. -/
def S (a b : ℕ) (Z : List Bool) : Conf :=
  ⟨rep a [true], 0, false :: true :: (rep b [true, false] ++ true :: true :: Z)⟩

/-- The head is at the right of `b` blocks. -/
def T (a b : ℕ) (Z : List Bool) : Conf :=
  ⟨rep b [true, false] ++ false :: true :: rep a [true], 0, true :: true :: Z⟩

/-- The head is at the left of `c` blocks `01`. -/
def V (a c : ℕ) (Z : List Bool) : Conf :=
  ⟨rep a [true], 1, true :: (rep c [false, true] ++ Z)⟩

theorem right (n : ℕ) (l r : List Bool) : shuttle.Reach ⟨l, 0, rep n [true, false] ++ r⟩
    ⟨rep n [true, false] ++ l, 0, r⟩ := Reach.right (fun _ _ => .of 2 rfl) n l r

theorem left (n : ℕ) (l r : List Bool) : shuttle.Reach
    ⟨rep n [false, true] ++ l, 0, true :: true :: r⟩
    ⟨l, 0, true :: true :: (rep n [true, false] ++ r)⟩ :=
  Reach.left (s := [true, true]) (fun _ _ => .of 4 rfl) n l r

theorem S_T (a b : ℕ) (Z : List Bool) : shuttle.Reach (S a b Z) (T a b Z) :=
  (Reach.of 2 rfl).trans (right b _ _)

theorem T_S (a b : ℕ) (Z : List Bool) :
    shuttle.Reach₁ (T a (b + 1) Z) (S (a + 1) b (false :: Z)) := by
  cases b with
  | zero => exact .of 6 rfl
  | succ b =>
    refine (Reach₁.of 6 rfl).trans ?_
    have h := left b (false :: false :: rep (a + 1) [true]) (true :: true :: false :: Z)
    rw [← rep_shift] at h
    refine h.trans ((Reach.of 4 rfl).trans ?_)
    exact .refl _

theorem T_V (a : ℕ) (Z : List Bool) : shuttle.Reach (T (a + 2) 0 Z) (V a 2 (false :: Z)) :=
  (Reach.of 4 rfl).trans ((Reach.of 4 rfl).trans (.refl _))

/-- The first part of a passage to the right. -/
theorem V_left (a c : ℕ) (Z : List Bool) : shuttle.Reach
    (V a c (false :: false :: false :: Z))
    ⟨false :: rep a [true], 0, true :: true :: (rep c [true, false] ++ true :: Z)⟩ := by
  have h : shuttle.Reach ⟨false :: rep a [true], 0, rep c [false, true] ++
      false :: false :: false :: Z⟩ ⟨rep c [false, true] ++ false :: rep a [true], 0,
        false :: false :: false :: Z⟩ := Reach.right (fun _ _ => .of 2 rfl) _ _ _
  exact (Reach.of 1 rfl).trans (h.trans ((Reach.of 4 rfl).trans (left c _ _)))

theorem V_V (a c : ℕ) (Z : List Bool) :
    shuttle.Reach (V (a + 3) c (false :: false :: false :: Z)) (V a (c + 3) Z) := by
  refine (V_left _ _ _).trans ((Reach.of 8 rfl).trans ?_)
  have e : V a (c + 3) Z = ⟨rep a [true], 1,
      true :: false :: true :: (false :: (rep (c + 1) [true, false] ++ true :: Z))⟩ := by
    rw [rep_shift, V]
    tape
    rw [rep_cons₂]
  rw [e]
  exact .refl _

theorem V_S (c : ℕ) (Z : List Bool) : shuttle.Reach (V 0 c (false :: false :: false :: true :: Z))
    (S 0 (c + 1) Z) :=
  (V_left _ _ _).trans ((Reach.of 4 rfl).trans (.refl _))

theorem V_T (c n : ℕ) : shuttle.Reach (V 1 c (false :: false :: false :: rep n [false]))
    (T 0 (c + 3) [true]) := by
  refine (V_left _ _ _).trans ((Reach.of 8 rfl).trans ?_)
  have h₁ := Reach.blanks (P := shuttle) n []
    (false :: true :: (rep (c + 2) [true, false] ++ [true])) 0
  have h₂ := Reach.unblank (P := shuttle) []
    (false :: true :: (rep (c + 2) [true, false] ++ [true])) 0
  have h₃ := right (c + 3) [false, true] []
  have h₄ : shuttle.Reach ⟨rep (c + 3) [true, false] ++ [false, true], 0, []⟩
    (T 0 (c + 3) [true]) := Reach.of 4 rfl
  tape
  rw [rep_cons₂, List.append_nil] at h₂
  exact h₁.trans (h₂.trans ((Reach.of 2 rfl).trans (h₃.trans h₄)))

end shuttle

theorem not_halts_shuttle {M : Machine 5} (hM : shuttle.Fits M) : ¬ Halts M := by
  have hS : ∀ j a b Z, shuttle.Reach (shuttle.S a (j + b) Z)
      (shuttle.S (a + j) b (rep j [false] ++ Z)) := by
    intro j
    induction j with
    | zero => intro a b Z; rw [Nat.zero_add]; exact .refl _
    | succ j ih =>
      intro a b Z
      rw [show j + 1 + b = j + (b + 1) by omega]
      exact (ih a (b + 1) Z).trans
        ((shuttle.S_T _ _ _).trans ((shuttle.T_S _ _ _).reach.trans (.refl _)))
  have hV : ∀ j a c Z, shuttle.Reach (shuttle.V (a + 3 * j) c (rep (3 * j) [false] ++ Z))
      (shuttle.V a (c + 3 * j) Z) := by
    intro j
    induction j with
    | zero => exact fun a c Z => .refl _
    | succ j ih =>
      intro a c Z
      have := (shuttle.V_V (a + 3 * j) c (rep (3 * j) [false] ++ Z)).trans (ih a (c + 3) Z)
      rwa [show c + 3 + 3 * j = c + 3 * (j + 1) by omega] at this
  refine hM.not_halts_of_chain (fun m => shuttle.T 0 (3 * m + 2) [true]) (.of 18 rfl) fun m => ?_
  have h₁ := hS (3 * m + 1) 1 0 [false, true]
  have h₂ := (shuttle.S_T (3 * m + 2) 0 (rep (3 * m + 1) [false] ++ [false, true])).trans
    (shuttle.T_V _ _)
  have h₃ := hV m 0 2 [false, false, false, true]
  have h₄ := shuttle.V_S (2 + 3 * m) []
  have h₅ := hS (3 * m + 3) 0 0 []
  have h₆ := (shuttle.S_T (3 * m + 3) 0 (rep (3 * m + 3) [false] ++ [])).trans
    (shuttle.T_V (3 * m + 1) _)
  have h₇ := hV m 1 2 [false, false, false, false]
  have h₈ := shuttle.V_T (2 + 3 * m) 1
  have e₁ : false :: (rep (3 * m + 1) [false] ++ [false, true]) =
      rep (3 * m) [false] ++ [false, false, false, true] := by tape
  have e₂ : false :: (rep (3 * m + 3) [false] ++ []) =
      rep (3 * m) [false] ++ [false, false, false, false] := by tape
  rw [e₁] at h₂
  rw [e₂] at h₆
  rw [Nat.zero_add] at h₃ h₅
  rw [show 1 + (3 * m + 1) = 3 * m + 2 by omega] at h₁
  rw [show 2 + 3 * m + 1 = 3 * m + 3 by omega] at h₄
  rw [show 1 + 3 * m = 3 * m + 1 by omega] at h₇
  rw [show 2 + 3 * m + 3 = 3 * (m + 1) + 2 by omega] at h₈
  exact (shuttle.T_S _ _ _).trans (h₁.trans (h₂.trans (h₃.trans (h₄.trans
    (h₅.trans (h₆.trans (h₇.trans h₈)))))))

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
