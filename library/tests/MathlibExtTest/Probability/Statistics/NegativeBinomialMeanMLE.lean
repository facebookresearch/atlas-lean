/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE

/-!
# Tests for maximum likelihood of a negative binomial mean

Direct evaluations of `nbBlockLogLik`, `nbProfileLogLik` and `nbLikelihood` by unfolding their
definitions, with role-swapped negatives (`S ≠ θ N`, `μ ≠ θ`) and the empty-block convention.
-/

@[expose] public section

open Real Finset
open MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE ProbabilityTheory

namespace MathlibExtTest.Probability.Statistics.NegativeBinomialMeanMLE

/-! ### `nbBlockLogLik` -/

/-- `θ = 2`, `N = 2`, `S = 3`, `μ = 1`: `3 log (1/3) + 4 log (2/3)`. -/
example : nbBlockLogLik 2 2 3 1 = 3 * log (1 / 3) + 4 * log (2 / 3) := by
  norm_num [nbBlockLogLik]

/-- The roles of `μ / (θ + μ)` and `θ / (θ + μ)` are not interchangeable. -/
example : nbBlockLogLik 2 2 3 1 ≠ 3 * log (2 / 3) + 4 * log (1 / 3) := by
  have h : log (1 / 3 : ℝ) < log (2 / 3) := log_lt_log (by norm_num) (by norm_num)
  have e : nbBlockLogLik 2 2 3 1 = 3 * log (1 / 3) + 4 * log (2 / 3) := by
    norm_num [nbBlockLogLik]
  rw [e]
  intro h'
  linarith

/-- `θ = 1`, `N = 2`, `S = 3`, `μ = 1`: both ratios are `1/2`. -/
example : nbBlockLogLik 1 2 3 1 = 3 * log (1 / 2) + 2 * log (1 / 2) := by
  norm_num [nbBlockLogLik]

/-! ### `nbProfileLogLik` -/

/-- `θ = 2`, `N = 2`, `S = 3`: the mean `3/2` gives `3 log (3/7) + 4 log (4/7)`. -/
example : nbProfileLogLik 2 2 3 = 3 * log (3 / 7) + 4 * log (4 / 7) := by
  norm_num [nbProfileLogLik, nbBlockLogLik]

/-- The profile evaluates at the mean `S / N`, not at `S`: the value at `μ = 3` differs. -/
example : nbProfileLogLik 2 2 3 ≠ nbBlockLogLik 2 2 3 3 := by
  have e1 : nbProfileLogLik 2 2 3 = 3 * log (3 / 7) + 4 * log (4 / 7) := by
    norm_num [nbProfileLogLik, nbBlockLogLik]
  have e2 : nbBlockLogLik 2 2 3 3 = 3 * log (3 / 5) + 4 * log (2 / 5) := by
    norm_num [nbBlockLogLik]
  rw [e1, e2]
  intro h
  have hab : log (3 / 7 : ℝ) = log 3 - log 7 := log_div (by norm_num) (by norm_num)
  have hcd : log (3 / 5 : ℝ) = log 3 - log 5 := log_div (by norm_num) (by norm_num)
  have hb : log (4 / 7 : ℝ) = 2 * log 2 - log 7 := by
    rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  have hd : log (2 / 5 : ℝ) = log 2 - log 5 := log_div (by norm_num) (by norm_num)
  rw [hab, hcd, hb, hd] at h
  -- `h` says `7 log 7 = 7 log 5 + 4 log 2`, i.e. `7⁷ = 5⁷ · 2⁴`, which is false.
  have h7 : log ((7 : ℝ) ^ 7) = log ((5 : ℝ) ^ 7 * 2 ^ 4) := by
    rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow]
    push_cast
    linarith
  have := log_injOn_pos (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) h7
  norm_num at this

/-- The empty sum gives the profile `0`: `S = 0` with `N = 5`. -/
example : nbProfileLogLik 2 5 0 = 0 := by
  simp [nbProfileLogLik, nbBlockLogLik]

/-! ### `nbLikelihood` -/

/-- Counts `0` and `1` with size `2` and mean `1`: `NB(0) NB(1) = (4/9) (8/27) = 32/243`. -/
example : nbLikelihood 2 1 ({0, 1} : Finset ℕ) id = 32 / 243 := by
  rw [nbLikelihood, prod_pair (by norm_num)]
  simp only [id, negBinomialReal, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one, rpow_two]
  norm_num

/-- At the sample mean `1/2` the same counts have the larger likelihood `512/3125`. -/
example : nbLikelihood 2 (1 / 2) ({0, 1} : Finset ℕ) id = 512 / 3125 := by
  rw [nbLikelihood, prod_pair (by norm_num)]
  simp only [id, negBinomialReal, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one, rpow_two]
  norm_num

/-- Size `1` and mean `1`: `NB(0) NB(1) = (1/2) (1/4) = 1/8`. -/
example : nbLikelihood 1 1 ({0, 1} : Finset ℕ) id = 1 / 8 := by
  rw [nbLikelihood, prod_pair (by norm_num)]
  simp only [id, negBinomialReal, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one, rpow_one]
  norm_num

/-- A positive count has likelihood `0` at the mean `0`. -/
example : nbLikelihood 2 0 ({0, 1} : Finset ℕ) id = 0 := by
  rw [nbLikelihood, prod_pair (by norm_num)]
  simp [negBinomialReal]

/-- The empty block has likelihood `1`. -/
example : nbLikelihood 2 1 (∅ : Finset ℕ) id = 1 := by
  simp [nbLikelihood]

end MathlibExtTest.Probability.Statistics.NegativeBinomialMeanMLE
