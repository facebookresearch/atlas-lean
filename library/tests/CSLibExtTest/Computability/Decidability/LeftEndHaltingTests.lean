/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.LeftEndHalting
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.SplitIfs

/-! # Tests for left-end halting Turing machines

The machine `rightLeft`, which moves right, then left, and then stops, is left-end halting: its run
enters the halting state when the head first returns to cell `0`, after exactly `2` steps, and cell
`0` then holds the left-end symbol. A machine with no transitions at all is not left-end halting, for any
alphabet, set of states, left-end symbol and halting state.
-/

namespace CSLibExtTest.Computability.Decidability.LeftEndHalting

open Turing Cslib.Decidability.LeftEndHalting

/-- A machine over the blank `0` and the left-end symbol `1`: in the start state `0` it moves right
and enters `1`; in `1` it moves left and enters `2`; it has no transition in `2`. -/
def rightLeft : TM0.Machine (Fin 2) (Fin 3) := fun s _ =>
  if s = 0 then some (1, TM0.Stmt.move Dir.right)
  else if s = 1 then some (2, TM0.Stmt.move Dir.left) else none

/-- After one step, `rightLeft` is in the state `1` with the head on cell `1`. -/
theorem rightLeft_run_one :
    runFromEmpty rightLeft 1 1 =
      some (⟨1, (TM0.init [(1 : Fin 2)] : TM0.Cfg (Fin 2) (Fin 3)).Tape.move Dir.right⟩, 1) := by
  have h := runFromEmpty_succ rightLeft 1 0
  rw [runFromEmpty_zero, Option.bind_some, stepPos_of_move_right rightLeft _ 1 rfl] at h
  exact h

/-- After two steps, `rightLeft` is in the state `2` with the head back on cell `0`. -/
theorem rightLeft_run_two :
    runFromEmpty rightLeft 1 2 =
      some (⟨2, ((TM0.init [(1 : Fin 2)] : TM0.Cfg (Fin 2) (Fin 3)).Tape.move Dir.right).move
        Dir.left⟩, 0) := by
  have h := runFromEmpty_succ rightLeft 1 1
  rw [rightLeft_run_one, Option.bind_some, stepPos_of_move_left rightLeft _ 2 rfl] at h
  exact h

/-- The run of `rightLeft` from the empty tape has no configuration after `n + 3` steps, for any
`n`. -/
theorem rightLeft_run_none (n : ℕ) : runFromEmpty rightLeft 1 (n + 3) = none := by
  induction n with
  | zero =>
    have h := runFromEmpty_succ rightLeft 1 2
    rw [rightLeft_run_two, Option.bind_some, (stepPos_eq_none_iff rightLeft _).2 rfl] at h
    exact h
  | succ n ih =>
    rw [show n + 1 + 3 = n + 3 + 1 by omega, runFromEmpty_succ, ih]
    rfl

/-- The states and head positions of the run of `rightLeft`. -/
theorem rightLeft_run (n : ℕ) (c : TM0.Cfg (Fin 2) (Fin 3)) (p : ℤ)
    (h : runFromEmpty rightLeft 1 n = some (c, p)) :
    (n = 0 ∧ c.q = 0 ∧ p = 0) ∨ (n = 1 ∧ c.q = 1 ∧ p = 1) ∨ (n = 2 ∧ c.q = 2 ∧ p = 0) := by
  match n, h with
  | 0, h =>
    rw [runFromEmpty_zero] at h
    obtain ⟨hc, hp⟩ := Prod.mk.inj (Option.some.inj h)
    exact Or.inl ⟨rfl, hc ▸ rfl, hp.symm⟩
  | 1, h =>
    rw [rightLeft_run_one] at h
    obtain ⟨hc, hp⟩ := Prod.mk.inj (Option.some.inj h)
    exact Or.inr (Or.inl ⟨rfl, hc ▸ rfl, hp.symm⟩)
  | 2, h =>
    rw [rightLeft_run_two] at h
    obtain ⟨hc, hp⟩ := Prod.mk.inj (Option.some.inj h)
    exact Or.inr (Or.inr ⟨rfl, hc ▸ rfl, hp.symm⟩)
  | n + 3, h =>
    rw [rightLeft_run_none] at h
    exact absurd h (by simp)

/-- `rightLeft` has no write step. -/
theorem rightLeft_ne_write (s : Fin 3) (a : Fin 2) (q : Fin 3) (b : Fin 2) :
    rightLeft s a ≠ some (q, TM0.Stmt.write b) := by
  unfold rightLeft
  split_ifs <;> simp

/-- `rightLeft` has no transition exactly in the state `2`. -/
theorem rightLeft_eq_none (s : Fin 3) (a : Fin 2) : rightLeft s a = none ↔ s = 2 := by
  unfold rightLeft
  fin_cases s <;> simp

/-- The machine that moves right and then left is left-end halting with left-end symbol `1` and
halting state `2`. -/
theorem rightLeft_isLeftEndHalting : IsLeftEndHalting rightLeft 1 2 where
  finite_alphabet := Finite.intro (Equiv.refl (Fin 2))
  finite_states := Finite.intro (Equiv.refl (Fin 3))
  leftEnd_ne_blank := by decide
  halt_no_transition a := (rightLeft_eq_none 2 a).2 rfl
  start_ne_halt := by decide
  head_nonneg n c p h := by
    rcases rightLeft_run n c p h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  never_writes_leftEnd _ c _ q _ := rightLeft_ne_write c.q c.Tape.head q 1
  never_writes_at_zero _ c q a _ := rightLeft_ne_write c.q c.Tape.head q a
  halts_in_halt _ c _ _ hnone := (rightLeft_eq_none c.q c.Tape.head).1 hnone
  halt_iff_first_return n c p h := by
    rcases rightLeft_run (n + 1) c p h with ⟨hn, -, -⟩ | ⟨hn, hq, hp⟩ | ⟨hn, hq, hp⟩
    · omega
    · have hn0 : n = 0 := by omega
      subst hn0 hp
      rw [hq]
      constructor
      · intro h2; exact absurd h2 (by decide)
      · rintro ⟨h0, -⟩; exact absurd h0 (by norm_num)
    · have hn1 : n = 1 := by omega
      subst hn1 hp
      refine ⟨fun _ => ⟨rfl, fun j hj1 hj2 c' p' hj => ?_⟩, fun _ => hq⟩
      have hj : j = 1 := by omega
      subst hj
      rcases rightLeft_run 1 c' p' hj with ⟨h, -, -⟩ | ⟨-, -, rfl⟩ | ⟨h, -, -⟩
      · omega
      · norm_num
      · omega

/-- The machine that moves right and then left halts after exactly `2` steps. -/
example : HaltsAfter rightLeft 1 2 2 :=
  (haltsAfter_iff rightLeft 1 2 2).2 ⟨_, _, rightLeft_run_two, rfl⟩

/-- After two steps of `rightLeft`, with the head back on cell `0`, the scanned cell holds the
left-end symbol `1`. -/
example : (((TM0.init [(1 : Fin 2)] : TM0.Cfg (Fin 2) (Fin 3)).Tape.move Dir.right).move
    Dir.left).nth 0 = 1 := by
  have h := (rightLeft_isLeftEndHalting.nth_eq_leftEnd_iff 2 _ 0 rightLeft_run_two 0).2 rfl
  simpa using h

/-- A machine with no transitions is not left-end halting, for any alphabet, set of states,
left-end symbol and halting state. -/
example {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (leftEnd : Γ) (qf : Λ) :
    ¬ IsLeftEndHalting (fun _ _ => none : TM0.Machine Γ Λ) leftEnd qf :=
  fun h => h.start_ne_halt (h.halts_in_halt 0 (TM0.init [leftEnd]) 0 (runFromEmpty_zero _ _) rfl)

end CSLibExtTest.Computability.Decidability.LeftEndHalting
