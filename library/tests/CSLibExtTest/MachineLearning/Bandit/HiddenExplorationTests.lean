/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.HiddenExploration
import Mathlib.Tactic
import MathlibExt.Analysis.SpecialFunctions.Integrals.AffineReciprocal

/-! Examples for obeyed recommendations, at $\mu = 1/3$, which lies in $(0, 1/2]$.

* Under full disclosure, arm 2 is never tried with probability $2/3$.
* Every policy whose unconditional gain of following a recommendation of arm 2 to the second agent
  is nonnegative sends that agent to arm 2 with probability at most $2/3$; the threshold policy is
  obeyed by every agent receiving a recommendation and attains $2/3$.
* The randomized recommendation $s(x) = 1 - x$: its obedience integral is $0$ and its probability
  $1/2$ is at most $2/3$.
* For the policy with thresholds $2/3$ and $9/10$, the unconditional gains of following a
  recommendation of arm 2 are $0$, $233/5400$ and $31/300$ for agents 2, 3 and 4, its second agent
  is sent to arm 2 with probability $2/3$, and at $R_1 = 19/20$ and $R_2 = 0$ one of the agents 2, 3
  and 4 is sent to arm 2.

The second example assumes a measurable feasible policy whose unconditional gain of following a
recommendation of arm 2 to the second agent is nonnegative; the other examples have no
hypothesis. -/

namespace CSLibExtTest.MachineLearning.Bandit.HiddenExploration

open Set Cslib.MachineLearning.Bandit.HiddenExploration

/-- Under full disclosure at $\mu = 1/3$, arm 2 is never tried with probability $2/3$. -/
example : prob (1 / 3) (fun x b => ∀ k, ¬ informedChoice (1 / 3) x (disclosed (1 / 3) x b k)) =
    2 / 3 := by
  rw [(disclosure_never_tried (by norm_num) (by norm_num)).2]
  norm_num

/-- At $\mu = 1/3$, every policy whose unconditional gain of following a recommendation of arm 2 to
the second agent is nonnegative sends that agent to arm 2 with probability at most $2/3$. -/
example (r : Rule) (hr : IsPolicy r) (h : 0 ≤ gainArm2 (1 / 3) r 0) :
    exploreProb (1 / 3) r 0 ≤ 2 / 3 := by
  have := exploreProb_le_two_mul (by norm_num) hr h
  linarith

/-- At $\mu = 1/3$, the threshold policy is obeyed by every agent receiving a recommendation and
attains $2/3$. -/
example : (∀ k, IsObeyed (1 / 3) (exploitAfter (1 / 3)) k) ∧
    exploreProb (1 / 3) (exploitAfter (1 / 3)) 0 = 2 / 3 := by
  obtain ⟨-, h1, h2⟩ := exploitAfter_obeyed (μ := 1 / 3) (by norm_num) (by norm_num)
  exact ⟨h1, by rw [h2]; norm_num⟩

/-- At $\mu = 1/3$, the randomized recommendation $s(x) = 1 - x$ of arm 2 to the second agent has
obedience integral $\int_0^1 (1 - x)(1/3 - x)\,dx = 0$ and probability $\int_0^1 (1 - x)\,dx = 1/2$,
at most $2/3$. -/
example : ∫ x in Icc (0 : ℝ) 1, (1 - x) * (1 / 3 - x) = 0 ∧ ∫ x in Icc (0 : ℝ) 1, (1 - x) = 1 / 2 ∧
    ∫ x in Icc (0 : ℝ) 1, (1 - x) ≤ 2 * (1 / 3) := by
  have h1 : ∫ x in Icc (0 : ℝ) 1, (1 - x) * (1 / 3 - x) = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h := integral_quadratic (1 / 3) (-4 / 3) 1 0 1
    rw [show (fun x : ℝ => (1 - x) * (1 / 3 - x)) = fun x => 1 / 3 + -4 / 3 * x + 1 * x ^ 2 by
      funext x; ring, h]
    norm_num
  have h2 : ∫ x in Icc (0 : ℝ) 1, (1 - x) = 1 / 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h := integral_quadratic 1 (-1) 0 0 1
    rw [show (fun x : ℝ => 1 - x) = fun x => 1 + -1 * x + 0 * x ^ 2 by funext x; ring, h]
    norm_num
  refine ⟨h1, h2, integral_le_two_mul (by norm_num) (by fun_prop) (fun x hx => ?_) h1.ge⟩
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The unconditional gains of following a recommendation of arm 2 under the policy with thresholds
$2/3$ and $9/10$ at $\mu = 1/3$, and its exploration by the second agent. -/
example : gainArm2 (1 / 3) twoThresholds 0 = 0 ∧ gainArm2 (1 / 3) twoThresholds 1 = 233 / 5400 ∧
    gainArm2 (1 / 3) twoThresholds 2 = 31 / 300 ∧ exploreProb (1 / 3) twoThresholds 0 = 2 / 3 :=
  twoThresholds_margins

/-- With the policy with thresholds $2/3$ and $9/10$, one of the agents 2, 3 and 4 is sent to arm 2
when $R_1 = 19/20$ and $R_2 = 0$. -/
example : ∃ k ≤ 2, twoThresholds k (19 / 20) false :=
  twoThresholds_obeyed.2.2 (19 / 20) ⟨by norm_num, by norm_num⟩ false

end CSLibExtTest.MachineLearning.Bandit.HiddenExploration
