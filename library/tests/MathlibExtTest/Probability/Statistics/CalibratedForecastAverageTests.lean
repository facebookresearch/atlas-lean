/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.CalibratedForecastAverage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests for averaging two calibrated forecasts

A fair coin $Y$ and two signals: given each value of the coin, the two signals are independent and
each equals it with probability $3/4$. The weights of the $8$ cases form a law (total $1$). The
forecast $p_j$ from signal $j$ is $3/4$ when the signal is $1$ and $1/4$ when it is $0$; both
forecasts are calibrated. Their average $p$ with $w = 1/2$ takes the values $1/4$, $1/2$ and $3/4$:

* $\mathbb{E}[(Y - p)\,p] = 3/128 = (1/4)(3/32)$, with $\mathbb{E}[(p_1 - p_2)^2] = 3/32$;
* the average is not calibrated: on the event $p = 3/4$, of probability $5/16$, the mean of $Y$ is
  $9/10$;
* $\mathrm{Cov}(Y, p) = 1/16$ and $\mathrm{Var}(p) = 5/128$, so
  $\mathrm{Cov}(Y, p) - \mathrm{Var}(p) = 3/128 > 0$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace MathlibExtTest.Probability.Statistics.CalibratedForecastAverage

open Finset MathlibExt.Probability.Statistics.CalibratedForecastAverage
  MathlibExt.Probability.FiniteProbability

-- The cases (coin, first signal, second signal) and their probabilities.
private noncomputable def P : Bool × Bool × Bool → ℝ := fun c =>
  1 / 2 * (if c.2.1 = c.1 then 3 / 4 else 1 / 4) * (if c.2.2 = c.1 then 3 / 4 else 1 / 4)

-- The coin as a number.
private noncomputable def Y : Bool × Bool × Bool → ℝ := fun c => if c.1 then 1 else 0

-- The forecast from the first signal.
private noncomputable def p₁ : Bool × Bool × Bool → ℝ := fun c => if c.2.1 then 3 / 4 else 1 / 4

-- The forecast from the second signal.
private noncomputable def p₂ : Bool × Bool × Bool → ℝ := fun c => if c.2.2 then 3 / 4 else 1 / 4

-- The weights are nonnegative.
private lemma P_nonneg (c : Bool × Bool × Bool) : 0 ≤ P c := by
  simp only [P]
  split_ifs <;> norm_num

-- The forecast from the first signal is calibrated.
private lemma calibrated₁ : IsCalibrated P Y p₁ := by
  intro v
  rw [sum_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, P, Y, p₁]
  by_cases h₁ : v = 1 / 4
  · subst h₁
    norm_num
  by_cases h₃ : v = 3 / 4
  · subst h₃
    norm_num
  have h₁' : (4 : ℝ)⁻¹ ≠ v := fun e => h₁ (by rw [← e]; norm_num)
  have h₃' : (3 / 4 : ℝ) ≠ v := fun e => h₃ e.symm
  simp [h₁', h₃']

-- The forecast from the second signal is calibrated.
private lemma calibrated₂ : IsCalibrated P Y p₂ := by
  intro v
  rw [sum_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, P, Y, p₂]
  by_cases h₁ : v = 1 / 4
  · subst h₁
    norm_num
  by_cases h₃ : v = 3 / 4
  · subst h₃
    norm_num
  have h₁' : (4 : ℝ)⁻¹ ≠ v := fun e => h₁ (by rw [← e]; norm_num)
  have h₃' : (3 / 4 : ℝ) ≠ v := fun e => h₃ e.symm
  simp [h₁', h₃']

-- The average of the two forecasts with weight `1 / 2`.
private noncomputable def avg : Bool × Bool × Bool → ℝ := fun c => 1 / 2 * p₁ c + (1 - 1 / 2) * p₂ c

/-- The weights of the cases form a law. -/
example : (∀ c, 0 ≤ P c) ∧ ∑ c, P c = 1 := by
  refine ⟨P_nonneg, ?_⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, P]
  norm_num

/-- The mean square difference of the two forecasts is $3/32$, and the defect of their average is
$3/128$. -/
example : ∑ c, P c * (p₁ c - p₂ c) ^ 2 = 3 / 32 ∧
    ∑ c, P c * (Y c - avg c) * avg c = 3 / 128 := by
  have hd : ∑ c, P c * (p₁ c - p₂ c) ^ 2 = 3 / 32 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, P, p₁, p₂]
    norm_num
  refine ⟨hd, ?_⟩
  rw [show avg = fun c => 1 / 2 * p₁ c + (1 - 1 / 2) * p₂ c from rfl]
  rw [(average_gap calibrated₁ calibrated₂ (1 / 2)).1, hd]
  norm_num

/-- The average is not calibrated: on the event $p = 3/4$, of probability $5/16$, the mean of the
coin is $9/10$. -/
example : ¬ IsCalibrated P Y (avg) ∧
    ∑ c ∈ univ.filter (fun c => avg c = 3 / 4), P c = 5 / 16 ∧
    ∑ c ∈ univ.filter (fun c => avg c = 3 / 4), P c * Y c =
      9 / 10 * (5 / 16) := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := (isCalibrated_average_iff P_nonneg calibrated₁ calibrated₂ (w := 1 / 2) (by norm_num)
      (by norm_num)).1 h (true, true, false) (by norm_num [P])
    norm_num [p₁, p₂] at this
  · rw [sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, P, avg, p₁, p₂]
    norm_num
  · rw [sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, P, Y, avg, p₁, p₂]
    norm_num

/-- The covariance of the coin with the average is $1/16$, the variance of the average is $5/128$,
and the covariance exceeds the variance by $3/128$. -/
example : covariance P Y avg = 1 / 16 ∧ variance P avg = 5 / 128 ∧
    covariance P Y avg - variance P avg = 3 / 128 ∧ variance P avg < covariance P Y avg := by
  have hP : ∑ c, P c = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, P]
    norm_num
  have hcov : covariance P Y avg = 1 / 16 := by
    rw [covariance_eq_sub hP]
    simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, P, Y, avg, p₁, p₂]
    norm_num
  have hvar : variance P avg = 5 / 128 := by
    rw [variance_eq_sub hP]
    simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, P, avg, p₁, p₂]
    norm_num
  refine ⟨hcov, hvar, by rw [hcov, hvar]; norm_num, ?_⟩
  exact (underconfident_iff P_nonneg calibrated₁ calibrated₂ (w := 1 / 2) (by norm_num)
    (by norm_num)).2 ⟨(true, true, false), by norm_num [P], by norm_num [p₁, p₂]⟩

end MathlibExtTest.Probability.Statistics.CalibratedForecastAverage
