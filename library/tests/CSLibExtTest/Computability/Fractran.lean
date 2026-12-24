/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Fractran
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tests of Fractran programs, their one-step function and halting -/

open Fractran

-- Conway's prime-generating program, the example in the introduction of Endrullis, Grabmayer and
-- Hendriks, *Complexity of Fractran and Productivity* (arXiv:0903.4366v3, p. 2).
private def primegame : List ℚ :=
  [17 / 91, 78 / 85, 19 / 51, 23 / 38, 29 / 33, 77 / 29, 95 / 23, 77 / 19, 1 / 17, 11 / 13,
    13 / 11, 15 / 14, 15 / 2, 55 / 1]

example : IsProgram primegame := by decide +kernel

-- Its run from 2 begins 2, 15, 825, 725, 1925, 2275, 425, 390, 330, 290, 770: each step uses the
-- first fraction that gives a natural number, so the order of the fractions matters.
example : step primegame 2 = some 15 ∧ step primegame 15 = some 825 ∧
    step primegame 825 = some 725 ∧ step primegame 725 = some 1925 := by
  decide +kernel

example : (fun o : Option ℕ ↦ o.bind (step primegame))^[10] (some 2) = some 770 := by
  decide +kernel

-- It never halts, as it contains the integer 55.
example (n : ℕ) : ¬ Halts primegame n :=
  not_halts_of_intCast_mem (by decide +kernel) (z := 55) (by decide +kernel) n

-- The least index decides, not the size of the product.
example : step [1 / 3, 2] 3 = some 1 ∧ step [2, 1 / 3] 3 = some 6 ∧ step [1 / 3, 2] 2 = some 4 := by
  decide +kernel

-- With no applicable fraction the step is undefined, and that counts as halting.
example : step [1 / 2] 3 = none ∧ Halts [1 / 2] 3 :=
  ⟨by decide +kernel, halts_of_step_eq_none (by decide +kernel)⟩

private theorem step_half (n : ℕ) : step [1 / 2] n = if n % 2 = 0 then some (n / 2) else none := by
  split_ifs with h
  · rw [step_eq_some_iff]
    refine ⟨[], 1 / 2, [], rfl, ?_, by simp⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [show 2 * k / 2 = k by omega]
    push_cast
    ring
  · rw [step_eq_none_iff]
    intro q hq m hm
    rw [List.mem_singleton] at hq
    subst hq
    have h2 : ((2 * m : ℕ) : ℚ) = n := by
      push_cast
      rw [hm]
      ring
    have h2' : 2 * m = n := by exact_mod_cast h2
    omega

-- Halving halts on every positive start, so it is a yes-instance of the uniform halting problem;
-- it halts where the value is odd, which need not be 1 (the run 6, 3 stops at 3).
example : [1 / 2] ∈ uniformHaltingProblem := by
  refine ⟨by decide +kernel, fun n₀ hn₀ ↦ ?_⟩
  induction n₀ using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 2 = 0
    · rw [halts_iff_of_step_eq_some (m := n / 2) (by rw [step_half]; simp [h])]
      exact ih (n / 2) (by omega) (by omega)
    · exact halts_of_step_eq_none (by rw [step_half]; simp [h])

-- The positive starts are what the problem asks about: from 0, halving never stops.
example : ¬ Halts [1 / 2] 0 := by
  rintro ⟨i, hi⟩
  rw [Function.iterate_fixed (show (some 0).bind (step [1 / 2]) = some 0 by decide +kernel)] at hi
  exact Option.some_ne_none 0 hi

-- Halting is reaching an undefined step, not reaching 1: this program passes through 1 forever.
example : step [1 / 2, 2] 1 = some 2 ∧ step [1 / 2, 2] 2 = some 1 ∧ ¬ Halts [1 / 2, 2] 1 :=
  ⟨by decide +kernel, by decide +kernel,
    not_halts_of_intCast_mem (by decide +kernel) (z := 2) (by decide +kernel) 1⟩

-- A program with an integer fraction is a no-instance.
example : [2] ∉ uniformHaltingProblem := fun h ↦
  not_halts_of_intCast_mem h.1 (z := 2) (by decide +kernel) 1 (h.2 1 one_pos)

-- The empty program halts at once and is a yes-instance.
example : [] ∈ uniformHaltingProblem :=
  ⟨by decide, fun n _ ↦ (step_nil_and_halts_nil n).2⟩

private theorem halts_neg_one {n : ℕ} (hn : 0 < n) : Halts [-1] n := by
  apply halts_of_step_eq_none
  rw [step_eq_none_iff]
  intro q hq m hm
  rw [List.mem_singleton] at hq
  subst hq
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hm' : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  linarith

-- Positivity matters: the list with the single entry -1 contains an integer and halts on every
-- positive start, but it is no Fractran program, so it is not a yes-instance.
example : ¬ IsProgram [-1] ∧ (∀ n₀ : ℕ, 0 < n₀ → Halts [-1] n₀) ∧
    [-1] ∉ uniformHaltingProblem :=
  have hP : ¬ IsProgram [-1] := by decide +kernel
  ⟨hP, fun _ ↦ halts_neg_one, fun h ↦ hP h.1⟩

example : IsProgram [1 / 2, 3] ∧ ¬ IsProgram [1 / 2, 0] := by decide +kernel

-- Halting agrees with termination of the state transition system.
example : (StateTransition.eval (step [1 / 2]) 6).Dom :=
  halts_iff_eval_dom.mp (by
    rw [halts_iff_of_step_eq_some (by decide +kernel : step [1 / 2] 6 = some 3)]
    exact halts_of_step_eq_none (by decide +kernel))
