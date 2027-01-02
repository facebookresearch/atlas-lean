/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MontyHall
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tests for Monty Hall with n doors

* With $3$ doors and the player at door $0$, the host who opens door $1$ unless the car is there,
  and door $2$ then, follows a rule that opens one door, and switching wins with probability $2/3$.
* With $100$ doors and $98$ opened, switching wins with probability $99/100$ against every rule.
* With $3$ doors and no door opened, switching and keeping the door both win with probability $1/3$.

The second example assumes a rule of the host that opens $98$ doors; the others have no hypothesis.
-/

namespace MathlibExtTest.Probability.MontyHall

open Finset MathlibExt.Probability.MontyHall

/-- The host who opens door $1$ unless the car is there, and door $2$ then. -/
noncomputable def classicHost : Fin 3 → Finset (Fin 3) → ℝ :=
  fun c S => if S = (if c = 1 then {2} else {1}) then 1 else 0

/-- With $3$ doors and the player at door $0$, the host who opens door $1$ unless the car is there,
and door $2$ then, follows a rule that opens one door, and switching wins with probability $2/3$. -/
example : IsHostRule 1 0 classicHost ∧ switchWin 0 classicHost = 2 / 3 := by
  have hh : IsHostRule 1 0 classicHost := by
    refine ⟨fun c S => by unfold classicHost; split_ifs <;> norm_num, ?_, ?_⟩
    · intro c S hS
      unfold classicHost at hS
      have hS' : S = (if c = 1 then {2} else {1}) := by
        by_contra h'
        exact hS (ite_eq_right_iff.2 fun h'' => absurd h'' h')
      subst hS'
      fin_cases c <;> decide
    · intro c
      unfold classicHost
      rw [Finset.sum_ite_eq' univ (if c = 1 then ({2} : Finset (Fin 3)) else {1})
        (fun _ => (1 : ℝ))]
      simp
  refine ⟨hh, ?_⟩
  rw [switchWin_eq hh (by norm_num)]
  norm_num

/-- With $100$ doors and $98$ opened, switching wins with probability $99/100$ against every rule
of the host. -/
example {h : Fin 100 → Finset (Fin 100) → ℝ} (hh : IsHostRule 98 0 h) :
    switchWin 0 h = 99 / 100 := by
  rw [switchWin_eq hh (by norm_num)]
  norm_num

/-- With $3$ doors and no door opened, switching and keeping the door both win with probability
$1/3$. -/
example : switchWin (0 : Fin 3) (fun _ S => if S = ∅ then 1 else 0) = 1 / 3 ∧
    stayWin (0 : Fin 3) (fun _ S => if S = ∅ then 1 else 0) = 1 / 3 := by
  have hh : IsHostRule 0 (0 : Fin 3) (fun _ S => if S = ∅ then 1 else 0) := by
    refine ⟨fun c S => by dsimp only; split_ifs <;> norm_num, ?_, fun c => by
      dsimp only
      rw [Finset.sum_ite_eq' univ (∅ : Finset (Fin 3)) (fun _ => (1 : ℝ))]
      simp⟩
    intro c S hS
    have hS' : S = ∅ := by
      by_contra h'
      exact hS (ite_eq_right_iff.2 fun h'' => absurd h'' h')
    subst hS'
    simp
  rw [switchWin_eq hh (by norm_num), stayWin_eq hh]
  norm_num

end MathlibExtTest.Probability.MontyHall
