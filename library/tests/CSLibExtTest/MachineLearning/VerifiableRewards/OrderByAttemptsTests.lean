/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.OrderByAttempts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the order of two models by the number of attempts

* A model that solves half of the problems for certain and never the others, against a model
  that solves every problem with probability `1/3`: the order changes once, at `K = 2`.
* The equality cases `c = m` and `c = M`.
* A problem that the second model never solves: the first model wins for large `k`.
* No attempt: `0 ^ 0 = 1`, so every sum is the total weight.

Every hypothesis of the statements is proved.
-/

open Cslib.MachineLearning.VerifiableRewards.OrderByAttempts

namespace CSLibExtTest.MachineLearning.VerifiableRewards.OrderByAttempts

/-- **Half the problems for certain against a third of every problem.** On each problem the attempts
are independent with the same failure probability, and shares refer to expectations. With two
problems of weight $1/2$, a model that fails the first with probability $0$ and the second with
probability $1$ leaves $1/2$ unsolved after $k \ge 1$ attempts. A model that fails every problem
with probability $2/3$ leaves $(2/3)^k$ unsolved: more at one attempt, less from two attempts on,
and after ten attempts its solved share $1 - (2/3)^{10}$ is above $0.98$. The change happens at
$K = 2$. -/
theorem half_against_third :
    (∀ k, 1 ≤ k → unsolved (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] k = 1 / 2) ∧
      (1 / 2 : ℝ) < 2 / 3 ∧ ((2 : ℝ) / 3) ^ 2 < 1 / 2 ∧ (98 / 100 : ℝ) < 1 - (2 / 3) ^ 10 ∧
      ∀ K, 2 ≤ K →
        (∀ k, 1 ≤ k → k < K → unsolved (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] k < (2 / 3) ^ k) →
        K = 2 := by
  have hval : ∀ k, 1 ≤ k → unsolved (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] k = 1 / 2 := by
    intro k hk
    simp [unsolved, Fin.sum_univ_two, zero_pow (by omega : k ≠ 0)]
  refine ⟨hval, by norm_num, by norm_num, by norm_num, fun K hK hbefore => ?_⟩
  by_contra h
  have := hbefore 2 (by norm_num) (by omega)
  rw [hval 2 (by norm_num)] at this
  norm_num at this

/-- **The steady model never loses when its failure probability is the mean.** On each problem the
attempts are independent with the same failure probability, and shares refer to expectations. With
two problems of weight $1/2$ and failure probabilities $0$ and $1$, of mean $1/2$, a model that
fails every problem with probability $1/2$ leaves $(1/2)^k$ unsolved after $k$ attempts, never more
than the other model. -/
theorem steady_at_the_mean (k : ℕ) :
    (1 / 2 : ℝ) ^ k ≤ unsolved (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] k := by
  refine (steady_against_uneven (ω := fun _ : Fin 2 => (1 / 2 : ℝ)) (b := ![0, 1])
    (fun _ => by norm_num) (by simp)
    (fun x => by fin_cases x <;> simp) (by norm_num)).1 ?_ k
  simp [Fin.sum_univ_two]

/-- **The steady model never wins when its failure probability is the largest.** With two problems
of weight $1/2$ and failure probabilities $0$ and $1$, a model that fails every problem with
probability $1$ leaves everything unsolved, never less than the other model. -/
theorem steady_at_the_largest (k : ℕ) :
    unsolved (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] k ≤ 1 ^ k := by
  refine (steady_against_uneven (ω := fun _ : Fin 2 => (1 / 2 : ℝ)) (b := ![0, 1])
    (fun _ => by norm_num) (by simp)
    (fun x => by fin_cases x <;> simp) (by norm_num)).2.1 (fun x _ => ?_) k
  fin_cases x <;> simp

/-- **A problem that is never solved.** On each problem the attempts are independent with the same
failure probability, and shares refer to expectations. With two problems of weight $1/2$, a model
that fails each with probability $1/2$ leaves fewer problems unsolved after $k \ge 2$ attempts than
a model that solves the first for certain and never solves the second. -/
theorem never_solved_problem (k : ℕ) (hk : 2 ≤ k) :
    unsolved (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 2, 1 / 2] k <
      unsolved (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] k := by
  have hlev : ∀ q' : ℝ, 1 < q' → levelWeight (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 2, 1 / 2] q' =
      levelWeight (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] q' := by
    intro q' hq'
    have h1 : (2⁻¹ : ℝ) ≠ q' := by intro h; norm_num at h; linarith
    have h2 : (0 : ℝ) ≠ q' := by intro h; linarith
    have h3 : (1 : ℝ) ≠ q' := by intro h; linarith
    simp [levelWeight, Fin.sum_univ_two, h1, h2, h3]
  have hA1 : levelWeight (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 2, 1 / 2] 1 = 0 := by
    simp [levelWeight, Fin.sum_univ_two]
  have hB1 : levelWeight (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] 1 = 1 / 2 := by
    simp [levelWeight, Fin.sum_univ_two]
  refine (hardest_level_decides (fun _ => by norm_num) (fun x => by fin_cases x <;> simp)
    (fun x => by fin_cases x <;> simp) one_pos hlev (by rw [hA1, hB1]; norm_num)).1 (1 / 2) k
    (by norm_num) (fun x _ => by fin_cases x <;> simp) ?_
  rw [hA1, hB1, one_pow]
  simp only [Fin.sum_univ_two]
  have : ((1 : ℝ) / 2) ^ k ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  norm_num at this ⊢
  linarith

/-- **No attempt.** After $0$ attempts every problem is unsolved, also for failure probability
$0$, since $0^0 = 1$: with two problems of weight $1/2$ the sum is $1$. -/
theorem no_attempt : unsolved (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 0] 0 = 1 := by
  simp [unsolved]

end CSLibExtTest.MachineLearning.VerifiableRewards.OrderByAttempts
