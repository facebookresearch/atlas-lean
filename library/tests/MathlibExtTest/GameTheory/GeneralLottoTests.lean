/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.GeneralLotto
import Mathlib.Tactic

/-! Examples for the continuous General Lotto game.

* Budgets $1$ and $2$: when the colonel with budget $1$ plays the mass $1/2$ at $0$ with mass $1/2$
  spread uniformly over $[0, 4]$ and the other the uniform law on $[0, 4]$, the first wins with
  probability $1/4$ and loses with probability $3/4$, and the value is $-1/2$.
* Equal budgets $1$ and $1$: the value is $0$.

Every hypothesis is proved. -/

namespace MathlibExtTest.GameTheory.GeneralLotto

open MeasureTheory MathlibExt.GameTheory.GeneralLotto

/-- Budgets $1$ and $2$: under the two optimal plans the weaker colonel wins with probability
one quarter and loses with probability three quarters. -/
example : ((weakPlan 1 2).prod (uniformPlan 2)).real {p | p.2 < p.1} = 1 / 4 ∧
    ((weakPlan 1 2).prod (uniformPlan 2)).real {p | p.1 < p.2} = 3 / 4 := by
  have h := winProb_loseProb_optimal (a := 1) (b := 2) one_pos one_le_two
  norm_num at h
  exact h

/-- Budgets $1$ and $2$: the value is $-1/2$. -/
example :
    IsGreatest {v | ∃ μ, IsPlan μ 1 ∧ ∀ ν, IsPlan ν 2 → v ≤ payoff μ ν} (-1 / 2) ∧
      IsLeast {v | ∃ ν, IsPlan ν 2 ∧ ∀ μ, IsPlan μ 1 → payoff μ ν ≤ v} (-1 / 2) := by
  have h := value (a := 1) (b := 2) one_pos one_le_two
  rw [show (1 : ℝ) / 2 - 1 = -1 / 2 by norm_num] at h
  exact h

/-- Equal budgets $1$ and $1$: the value is $0$. -/
example :
    IsGreatest {v | ∃ μ, IsPlan μ 1 ∧ ∀ ν, IsPlan ν 1 → v ≤ payoff μ ν} 0 ∧
      IsLeast {v | ∃ ν, IsPlan ν 1 ∧ ∀ μ, IsPlan μ 1 → payoff μ ν ≤ v} 0 := by
  have h := value (a := 1) (b := 1) one_pos le_rfl
  rw [show (1 : ℝ) / 1 - 1 = 0 by norm_num] at h
  exact h

end MathlibExtTest.GameTheory.GeneralLotto
