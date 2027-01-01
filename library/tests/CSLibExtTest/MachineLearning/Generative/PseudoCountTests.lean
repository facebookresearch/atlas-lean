/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Generative.PseudoCount

/-!
# Tests for pseudo-counts from a density model

* With `ρ = 1/4` and `ρ' = 1/2`, the pseudo-count is `1/2` and the total `2`, the only solution of
  the recoding equations, and the prediction gain `log 2` bounds the pseudo-count by `1`.
* With `ρ' = 1` the recoding equations force `ρ = 1`, so they have no solution when `ρ < 1`.
* Two categories with counts `3` and `2`: maximum likelihood gives the pseudo-count `3` and the
  total `5`; Laplace smoothing gives `4` and `7`.
-/

namespace CSLibExtTest.MachineLearning.Generative.PseudoCount

open Real Cslib.MachineLearning.Categorical Cslib.MachineLearning.PseudoCount

example : (1 / 4 : ℝ) * (1 - 1 / 2) / (1 / 2 - 1 / 4) = 1 / 2 ∧
    (1 - 1 / 2 : ℝ) / (1 / 2 - 1 / 4) = 2 := by
  norm_num

-- The only solution of the recoding equations for `ρ = 1/4` and `ρ' = 1/2`.
example (N n : ℝ) (hn : n ≠ 0) (hn1 : n ≠ -1) :
    (1 / 4 : ℝ) = N / n ∧ (1 / 2 : ℝ) = (N + 1) / (n + 1) ↔ N = 1 / 2 ∧ n = 2 := by
  rw [((recoding (by norm_num) (by norm_num) (by norm_num)).1 N n hn hn1)]
  norm_num

-- The prediction-gain bound for `ρ = 1/4` and `ρ' = 1/2`: the pseudo-count `1/2` is at most `1`.
example : (1 / 4 : ℝ) * (1 - 1 / 2) / (1 / 2 - 1 / 4) ≤ 1 / (exp (log (1 / 2) - log (1 / 4)) - 1) :=
  (recoding (ρ := 1 / 4) (ρ' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).2.2.2
    (by norm_num)

-- With `ρ' = 1`, the recoding equations force `ρ = 1`.
example (ρ N n : ℝ) (hn : n ≠ 0) (hn1 : n ≠ -1) (hρ : ρ = N / n)
    (hρ' : (1 : ℝ) = (N + 1) / (n + 1)) : ρ = 1 := by
  have hn1' : n + 1 ≠ 0 := fun h => hn1 (by linarith)
  rw [eq_div_iff hn1', one_mul] at hρ'
  rw [hρ, show N = n by linarith, div_self hn]

/-- Counts `3` and `2` for two categories. -/
def counts : Bool → ℕ := fun b => if b then 3 else 2

-- Maximum likelihood: the pseudo-count of `true` is its count `3`, and the total is `5`.
example : (mle counts).weights true * (1 - (mle (Function.update counts true 4)).weights true) /
      ((mle (Function.update counts true 4)).weights true - (mle counts).weights true) = 3 ∧
    (1 - (mle (Function.update counts true 4)).weights true) /
      ((mle (Function.update counts true 4)).weights true - (mle counts).weights true) = 5 := by
  have h := recoding_mle counts true (by decide) rfl rfl
  norm_num [counts] at h ⊢
  exact h

-- Laplace smoothing: the pseudo-count of `true` is `3 + 1`, and the total is `5 + 2`.
example : (laplace counts).weights true *
        (1 - (laplace (Function.update counts true 4)).weights true) /
      ((laplace (Function.update counts true 4)).weights true - (laplace counts).weights true) =
        4 ∧
    (1 - (laplace (Function.update counts true 4)).weights true) /
      ((laplace (Function.update counts true 4)).weights true - (laplace counts).weights true) =
        7 := by
  have h := recoding_laplace (by decide) counts true rfl rfl
  norm_num [counts] at h ⊢
  exact h

end CSLibExtTest.MachineLearning.Generative.PseudoCount
