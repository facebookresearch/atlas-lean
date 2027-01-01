/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SilentDuel
import Mathlib.Tactic

/-!
# Tests for the silent duel

Examples for the zero-sum silent-duel payoff with one shot each, independent hit trials given firing
times in $[0,1]$ and hit probability $x$ at time $x$. The timing draws are independent when two laws
are compared.

* Against an opponent who fires at time $1/10$, the law with density $1/(4x^3)$ on $[1/3, 1]$ scores
  $7/20$; against one who fires at time $1/2$ it scores $0$.
* This law fires at time $1/2$ or before with probability $5/8$.
* The Dirac measure at $1/10$ is a law of firing times, and the law with density $1/(4x^3)$ on
  $[1/3, 1]$ scores at least $0$ against it.

Every hypothesis of the examples is proved.
-/

namespace MathlibExtTest.GameTheory.SilentDuel

open MeasureTheory Set MathlibExt.GameTheory.SilentDuel

/-- Against an opponent who fires at time $1/10$, the law with density $1/(4x^3)$ on $[1/3, 1]$
scores $7/20$. -/
example : ∫ x, payoff x (1 / 10) ∂duelLaw = 7 / 20 := by
  rw [integral_payoff_duelLaw (by norm_num), ite_eq_left (by norm_num)]
  norm_num

/-- Against an opponent who fires at time $1/2$, the law with density $1/(4x^3)$ on $[1/3, 1]$
scores $0$. -/
example : ∫ x, payoff x (1 / 2) ∂duelLaw = 0 := by
  rw [integral_payoff_duelLaw (by norm_num), ite_eq_right (by norm_num)]

/-- The law with density $1/(4x^3)$ on $[1/3, 1]$ fires at time $1/2$ or before with probability
$5/8$. -/
example : duelLaw.real (Iic (1 / 2)) = 5 / 8 := by
  rw [duelLaw_facts.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The Dirac measure at $1/10$ is a law of firing times, and the law with density $1/(4x^3)$ on
$[1/3, 1]$ scores at least $0$ against it. -/
example :
    IsTiming (Measure.dirac (1 / 10 : ℝ)) ∧ 0 ≤ gamePayoff duelLaw (Measure.dirac (1 / 10)) := by
  have h : IsTiming (Measure.dirac (1 / 10 : ℝ)) := by
    refine ⟨inferInstance, ?_⟩
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp only [mem_compl_iff, mem_Icc, not_and, not_le, indicator_apply_eq_zero, Pi.one_apply,
      one_ne_zero, imp_false]
    norm_num
  exact ⟨h, duelLaw_optimal.2.1 _ h⟩

end MathlibExtTest.GameTheory.SilentDuel
