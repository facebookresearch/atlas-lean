/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OptimisticOptimization.AnytimeBudgets
import Mathlib.Tactic.NormNum

/-!
# Tests for runs with growing budgets

* Doubling, $q = 2$: at the last time $T = 14$ at which the run with budget $4$ is the last
  completed run, $T + 2 = 16 = 4 \cdot 4$.
* Doubling: at every time $T$ at which the run with budget $4$ is the last completed run,
  $T < 16$.
* Doubling with errors at most $n^{-1/2}$: the last completed run at every time $T$ has error at
  most $2 T^{-1/2}$.
* For every integer $q \ge 2$, the factor $q^2/(q - 1)$ is at least $4$.
* Budgets $1, 1, 1, \dots$: for $K = 3$ some run $k$ has $3 < S_{k+2} - 1$.

The second and third examples assume that $T$ is a time at which the run in question is the last
completed run, and the example on the factor $q^2/(q - 1)$ assumes $q \ge 2$; every other hypothesis
is proved.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.AnytimeBudgets

open Finset Cslib.MachineLearning.OptimisticOptimization.AnytimeBudgets

/-- With doubling, the run with budget $4$ is the last completed run at the times
$7 \le T < S_4 = 15$, and the last of them, $14$, satisfies $14 + 2 = 16$. -/
example : (2 - 1) * (∑ j ∈ range (2 + 2), 2 ^ j - 1) + 2 = 2 ^ 2 * 2 ^ 2 :=
  ((lastRun_geometric (le_refl 2)).2.1 2).2

/-- With doubling, every time $T$ at which the run with budget $4$ is the last completed run, the
times $7 \le T < 15$, satisfies $T < 16$. -/
example (T : ℕ) (h1 : 7 ≤ T) (h2 : T < 15) : T < 16 := by
  have h := (lastRun_geometric (le_refl 2)).1 2 T (by simp [sum_range_succ]; omega)
    (by simp [sum_range_succ]; omega)
  omega

/-- With doubling and errors at most $n^{-1/2}$ for the budget $n$, the last completed run $k$ at
every time $T$ has error at most $2 T^{-1/2}$. -/
example (k T : ℕ) (h1 : ∑ j ∈ range (k + 1), 2 ^ j ≤ T) (h2 : T < ∑ j ∈ range (k + 2), 2 ^ j) :
    ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) ≤ 2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h := (error_lastRun_le (q := 2) (le_refl 2) (c := 1) (α := 1 / 2)).1 zero_le_one
    (by norm_num) k T h1 h2
  have h4 : ((((2 : ℕ) : ℝ)) ^ 2 / ((2 : ℕ) - 1 : ℝ)) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (((2 : ℕ) : ℝ)) ^ 2 / ((2 : ℕ) - 1 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4] at h
  simpa using h

/-- For every integer $q \ge 2$, the factor $q^2/(q - 1)$ of the budgets $q^k$ is at least $4$, the
factor of doubling. -/
example (q : ℕ) (hq : 2 ≤ q) : (4 : ℝ) ≤ (q : ℝ) ^ 2 / (q - 1) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg ((q : ℝ) - 2)]

/-- With the budgets $1, 1, 1, \dots$ and $K = 3$, some run $k$ has $3 \cdot 1 < S_{k+2} - 1$. -/
example : ∃ k : ℕ, (3 : ℝ) * ((fun _ => 1 : ℕ → ℕ) k : ℝ) <
    ((∑ j ∈ range (k + 2), (fun _ => 1 : ℕ → ℕ) j : ℕ) : ℝ) - 1 :=
  exists_lastRun_gt (fun _ => le_refl 1) (by norm_num)

end CSLibExtTest.MachineLearning.OptimisticOptimization.AnytimeBudgets
