/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.RewardMomentRecursion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the moment recursion of Markov chains with transition rewards

From state `0` the chain stays with probability `1/2` or moves to the absorbing state `1`; every
transition out of `0` pays `1` and every transition out of `1` pays nothing. The recursion gives
the mean total reward `1` over one transition and `3/2` over two from state `0`.
-/

namespace MathlibExtTest.Probability.MarkovChain.RewardMomentRecursion

open MeasureTheory MathlibExt.Probability.MarkovChain.RewardMomentRecursion

noncomputable section

-- The transition matrix: from `0` to `0` or `1` with probability `1/2` each; `1` is absorbing.
def P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 1 / 2, 1]

-- Rewards: `1` out of state `0`, `0` out of state `1`.
def q : Fin 2 → Fin 2 → Measure ℝ := fun _ j => Measure.dirac (if j = 0 then 1 else 0)

instance (i j : Fin 2) : IsProbabilityMeasure (q i j) := by
  unfold q
  infer_instance

theorem P_nonneg (i j : Fin 2) : 0 ≤ P i j := by
  fin_cases i <;> fin_cases j <;> norm_num [P]

theorem P_col (j : Fin 2) : ∑ i, P i j = 1 := by
  fin_cases j <;> norm_num [P, Fin.sum_univ_two]

theorem q_int (k : ℕ) (i j : Fin 2) : Integrable (fun r : ℝ => r ^ k) (q i j) :=
  integrable_dirac (by simp)

theorem rho0 (n : ℕ) : pathMoment P q 0 n = 1 :=
  funext fun s => pathMoment_zero_left P_nonneg P_col n s

theorem rho_zero {k : ℕ} (hk : k ≠ 0) : pathMoment P q k 0 = 0 :=
  funext fun s => pathMoment_zero_right hk s

-- The mean total reward over one transition is `1` from state `0` and `0` from state `1`,
theorem rho1_one : pathMoment P q 1 1 = ![1, 0] := by
  have h := pathMoment_succ (P := P) (q := q) P_nonneg q_int 1 0
  dsimp only at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, rho0,
    rho_zero (k := 1) one_ne_zero, Matrix.mulVec_zero, smul_zero, add_zero]
  funext s
  fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Matrix.hadamard, q, integral_dirac, P,
    Fin.sum_univ_two]

-- and over two transitions from state `0` it is `3/2`.
example : pathMoment P q 1 2 0 = 3 / 2 := by
  have h := congrFun (pathMoment_succ (P := P) (q := q) P_nonneg q_int 1 1) 0
  dsimp only at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, rho0, rho1_one]
  norm_num [Matrix.mulVec, dotProduct, Matrix.hadamard, q, integral_dirac, P,
    Fin.sum_univ_two, Matrix.vecHead, Function.swap]

end

end MathlibExtTest.Probability.MarkovChain.RewardMomentRecursion
