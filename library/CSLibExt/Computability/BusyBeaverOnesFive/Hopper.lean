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
# A binary counter with a moving separator

The right side is a binary counter with the digits `100` and `111`, lowest digit first. When the
digits in front of a separator are full, the separator moves away from the head by one digit.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- `1RB1RA_1LC0LD_---1LD_1RE1LE_0RA0LB` -/
def hopper : Program := Ten.at ⟨some (true, true, 1), some (true, true, 0),
  some (true, false, 2), some (false, false, 3), none, some (true, false, 3),
  some (true, true, 4), some (true, false, 4), some (false, true, 0), some (false, false, 1)⟩

namespace hopper

/-- The counter shows `m` zeros, followed by `t`. -/
def E (l : List Bool) (m : ℕ) (t : List Bool) : Conf :=
  ⟨l, 4, false :: (rep m [true, false, false] ++ t)⟩

/-- The head has passed `m` ones. -/
def F (l : List Bool) (m : ℕ) (t : List Bool) : Conf :=
  ⟨rep m [true, true, true] ++ false :: l, 0, t⟩

theorem reset (n : ℕ) (l r : List Bool) :
    hopper.Reach (back (rep n [true, true, true] ++ l) 4 r)
      (back l 4 (rep n [true, false, false] ++ r)) := Reach.back (fun _ _ => .of 3 rfl) n l r

theorem increment (l t : List Bool) (m : ℕ) :
    hopper.Reach (F l m (true :: false :: false :: t)) (E l m (true :: true :: true :: t)) :=
  (Reach.of 5 rfl).trans (reset m (false :: l) _)

theorem fill (l t : List Bool) (m : ℕ) : hopper.Reach (E l m t) (F l m t) := by
  induction m generalizing t with
  | zero => exact .of 1 rfl
  | succ m ih =>
    have h := ih (true :: false :: false :: t)
    have h' := ih (true :: true :: true :: t)
    have e : E l m (true :: false :: false :: t) = E l (m + 1) t := by
      simp only [E]
      rw [rep_succ, List.append_assoc, ← rep_append]
      rfl
    rw [e] at h
    refine h.trans ((increment _ _ _).trans (h'.trans ((Reach.of 3 rfl).trans ?_)))
    exact .refl _

theorem hop (l t : List Bool) (m : ℕ) :
    hopper.Reach₁ (E l m (false :: true :: t)) (E l m (true :: false :: t)) :=
  (fill l _ m).trans₁ ((Reach₁.of 2 rfl).trans (reset m (false :: l) _))

theorem cross (l t : List Bool) (m : ℕ) : hopper.Reach (E l m (true :: false :: true :: t))
    ⟨l, 1, false :: (rep (m + 1) [false, true, false] ++ t)⟩ := by
  have h : hopper.Reach
      (back (rep m [true, true, true] ++ false :: l) 1 (false :: true :: false :: t))
      (back (false :: l) 1 (rep m [false, true, false] ++ false :: true :: false :: t)) :=
    Reach.back (fun _ _ => .of 3 rfl) m _ _
  have e : rep m [false, true, false] ++ false :: true :: false :: t =
      rep (m + 1) [false, true, false] ++ t := rep_append m [false, true, false] t
  rw [e] at h
  exact (fill l _ m).trans ((Reach.of 5 rfl).trans h)

theorem cross_one (t : List Bool) (m : ℕ) : hopper.Reach (E [true] m (true :: false :: true :: t))
    (E [true] (m + 1) (true :: false :: t)) := by
  refine (cross _ _ m).trans ((Reach.of 6 rfl).trans ?_)
  have h := (hop [true] (rep (m + 1) [false, true, false] ++ t) 0).reach
  have e : true :: false :: (rep (m + 1) [false, true, false] ++ t) =
      rep (m + 1) [true, false, false] ++ true :: false :: t :=
    rep_rotate (m + 1) [true, false] [false] t
  simp only [E, rep_zero, List.nil_append] at h ⊢
  rw [e] at h
  exact h

theorem cross_two (t : List Bool) (m : ℕ) :
    hopper.Reach (E [true, true] m (true :: false :: true :: t))
      (E [] 2 (rep m [false, true, false] ++ t)) := by
  refine (cross _ _ m).trans ((Reach.of 3 rfl).trans ((Reach.of 4 rfl).trans ?_))
  exact (Reach.of 3 rfl).trans (reset 1 [false] _)

theorem hops (l t : List Bool) (j m : ℕ) :
    hopper.Reach (E l m (false :: (rep j [true, false, false] ++ t)))
      (E l (m + j) (false :: t)) := by
  induction j generalizing m with
  | zero => exact .refl _
  | succ j ih =>
    have h := (hop l (false :: false :: (rep j [true, false, false] ++ t)) m).reach.trans
      (Reach.refl _)
    have e : E l m (true :: false :: false :: false :: (rep j [true, false, false] ++ t)) =
        E l (m + 1) (false :: (rep j [true, false, false] ++ t)) := by
      simp only [E]
      rw [rep_succ, List.append_assoc, ← rep_append]
      rfl
    rw [e] at h
    rw [show m + (j + 1) = m + 1 + j by omega]
    exact h.trans (ih (m + 1))

theorem hops' (l t : List Bool) (j m : ℕ) :
    hopper.Reach (E l m (rep j [false, true, false] ++ t)) (E l (m + j) t) := by
  induction j generalizing m with
  | zero => exact .refl _
  | succ j ih =>
    have h := (hop l (false :: (rep j [false, true, false] ++ t)) m).reach.trans (Reach.refl _)
    have e : E l m (true :: false :: false :: (rep j [false, true, false] ++ t)) =
        E l (m + 1) (rep j [false, true, false] ++ t) := by
      simp only [E]
      rw [rep_succ, List.append_assoc, ← rep_append]
      rfl
    rw [e] at h
    rw [show m + (j + 1) = m + 1 + j by omega]
    exact h.trans (ih (m + 1))

theorem overflow (l : List Bool) (m : ℕ) : hopper.Reach (E l m [true])
    (E (true :: l) 0 (false :: (rep m [true, false, false] ++ [true, true, true]))) := by
  have h₁ := (Reach.unblank (P := hopper) l (false :: (rep m [true, false, false] ++ [true]))
    4).trans (Reach.unblank _ _ _)
  have e : false :: (rep m [true, false, false] ++ [true]) ++ [false] ++ [false] =
      false :: (rep (m + 1) [true, false, false] ++ []) := by
    have := rep_append m [true, false, false] []
    simp only [List.append_nil, List.cons_append, List.append_assoc, List.nil_append] at this ⊢
    exact congrArg (false :: ·) this
  rw [e] at h₁
  have h₂ := fill l [] (m + 1)
  have h₃ : hopper.Reach (back (rep (m + 1) [true, true, true] ++ false :: l) 3 [true, true])
      (back (false :: l) 3 (rep (m + 1) [false, false, true] ++ [true, true])) :=
    Reach.back (fun _ _ => .of 3 rfl) (m + 1) _ _
  have e' := rep_rotate (m + 1) [false, false] [true] [true, true]
  refine h₁.trans (h₂.trans ((Reach.of 3 rfl).trans (h₃.trans ((Reach.of 1 rfl).trans ?_))))
  have e₂ : rep (m + 1) [false, false, true] ++ [true, true] =
      false :: false :: (rep m [true, false, false] ++ [true, true, true]) := by
    have := rep_rotate m [false, false] [true] [true, true, true]
    simp only [List.cons_append, List.nil_append] at this ⊢
    rw [this, rep_succ]
    have h := rep_append m [false, false, true] [true, true]
    simp only [List.cons_append, List.nil_append] at h ⊢
    rw [h]
  simp only [E, rep_zero, List.nil_append]
  rw [← e₂]
  exact .refl _

/-- The configurations at the start of each round. -/
def Q (j : ℕ) : Conf := E [true] 0 (false :: (rep j [true, false, false] ++ [true, true, true]))

theorem round (j : ℕ) : hopper.Reach₁ (Q j) (Q (j + 4)) := by
  have h₁ := hops [true] [true, true, true] j 0
  rw [Nat.zero_add] at h₁
  have h₂ := hop [true] [true, true] j
  have h₃ := (cross_one [true] j).trans (cross_one [] (j + 1))
  have h₄ : hopper.Reach (E [true] (j + 2) [true, false]) (E [true] (j + 2) [true]) := by
    have := Reach.blank (P := hopper) [true]
      (false :: (rep (j + 2) [true, false, false] ++ [true])) 4
    simp only [E]
    simpa using this
  have h₅ := (overflow [true] (j + 2)).trans (hops _ _ _ _)
  rw [Nat.zero_add] at h₅
  have h₆ := (hop [true, true] [true, true] (j + 2)).reach.trans (cross_two [true] (j + 2))
  have h₇ := (hops' [] [true] (j + 2) 2).trans (overflow [] _)
  rw [show 2 + (j + 2) = j + 4 by omega] at h₇
  exact h₁.trans₁ (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))

theorem rounds (j : ℕ) {q₀ : Fin 5} (h : hopper.Reach ⟨[], q₀, []⟩ (Q j)) {M : Machine 5}
    (hM : hopper.Fits M) : ¬ HaltsIn M q₀ :=
  hM.not_halts_of_chain (fun n => Q (j + 4 * n)) h fun n => round (j + 4 * n)

end hopper

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
