/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingSureArm
import Mathlib.Tactic

/-! Examples for Thompson sampling with independent uniform priors on two arms with Bernoulli
rewards, arm $0$ of success probability $1$ and arm $1$ of success probability $0$.

* In the first round, with no history, arm $1$ is played with probability $1/2$.
* After two plays of arm $0$ paying $1$ and one play of arm $1$ not paying $1$, the next play is arm
  $1$ with probability $1/10$.
* Arm $1$ has not been played after $3$ rounds with probability $1/4$, and has been played exactly
  once after $10$ rounds with probability $1/2$.
* The probability of at least $3$ plays of arm $1$ in $10$ rounds is at most half the probability of
  at least $2$ plays.
* The regret over $10$ rounds lies between $29/22$ and $(e + 1)/2$.

The second example assumes a history of $3$ rounds with one play of arm $1$ in which every play of
arm $0$ paid $1$ and no play of arm $1$ did; the others have no hypothesis.-/

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonSureArm

open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.ThompsonSureArm

/-- In the first round, with the empty history, arm $1$ is played with probability $1/2$. -/
example : (thompsonSampling.kernel 0 (default : History 2 0)).real {1} = 1 / 2 := by
  rw [real_kernel_one _ (by simp [successCount, pullCount]) (by simp [successCount])]
  simp [pullCount]

/-- After a history of $3$ rounds with one play of arm $1$, every play of arm $0$ paying $1$ and the
play of arm $1$ not paying $1$, arm $1$ is played with probability $1/10$. -/
example (h : History 2 3) (h0 : successCount 0 h = pullCount 0 h) (h1 : successCount 1 h = 0)
    (hb : pullCount 1 h = 1) : (thompsonSampling.kernel 3 h).real {1} = 1 / 10 := by
  rw [real_kernel_one h h0 h1, hb]
  norm_num [Nat.choose]

/-- Arm $1$ has not been played after $3$ rounds with probability $1/4$. -/
example : (canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling 3).real
    {h | pullCount 1 h = 0} = 1 / 4 := by
  rw [real_pullCount_eq_zero]
  norm_num

/-- Arm $1$ has been played exactly once after $10$ rounds with probability $1/2$. -/
example : (canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling 10).real
    {h | pullCount 1 h = 1} = 1 / 2 :=
  real_pullCount_eq_one (by norm_num)

/-- The probability of at least $3$ plays of arm $1$ in $10$ rounds is at most half the probability
of at least $2$ plays. -/
example : (canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling 10).real
      {h | 3 ≤ pullCount 1 h} ≤
    (canonicalLaw (bernoulliEnvironment ![1, 0]) thompsonSampling 10).real
      {h | 2 ≤ pullCount 1 h} / 2 := by
  exact_mod_cast real_pullCount_ge_succ_le 10 (k := 2) (by norm_num)

/-- The regret over $10$ rounds lies between $29/22$ and $(e + 1)/2$. -/
example : 29 / 22 ≤ regret (bernoulliEnvironment ![1, 0]) thompsonSampling 10 ∧
    regret (bernoulliEnvironment ![1, 0]) thompsonSampling 10 ≤ (Real.exp 1 + 1) / 2 := by
  refine ⟨?_, regret_le 10⟩
  have := le_regret 10
  norm_num at this ⊢
  linarith

end CSLibExtTest.MachineLearning.Bandit.ThompsonSureArm
