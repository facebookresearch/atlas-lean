/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.RickerSIHydraEffect
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the infection-induced hydra effect in a Ricker SI model

For growth $r = 10$, density dependence $b = 2$, death probability $d = 1/2$ and transmission
$\beta = 1$, with infected hosts that neither reproduce ($w = 0$) nor die faster ($\mu = 0$), the
threshold constant is $C = 2$ and $d/r = 1/20 < e^{-2}$. So the model has exactly one endemic
fixed point, its effective reproducing population is below the disease-free level, and since
$w = 0 < 1 - \beta/b$ and $d \ge 1/2$ its total population exceeds the disease-free level. The
disease-free level is a fixed point of the disease-free system. For growth $1$ instead, with fully
fecund infected hosts ($w = 1$), the page's bound $\ln\frac rd < \frac{wbd}{\beta(1 - d)}$ holds
and the model has no endemic fixed point.
-/

open Real Domains.Biology.Epidemiology.RickerSIHydraEffect

/-- Growth $10$, density dependence $2$, death probability $1/2$ and transmission $1$. -/
private noncomputable def example₁ : Params where
  r := 10
  b := 2
  d := 1 / 2
  β := 1
  r_pos := by norm_num
  b_pos := by norm_num
  d_pos := by norm_num
  d_lt_one := by norm_num
  β_pos := by norm_num

-- The threshold constant is two.
example : example₁.endemicThreshold 0 = 2 := by
  rw [Params.endemicThreshold_eq_div, Params.infectedSurvival_eq]
  norm_num [example₁]

-- `d / r < e^{-C}`.
private theorem below_threshold : example₁.d / example₁.r < exp (-example₁.endemicThreshold 0) := by
  have hC : example₁.endemicThreshold 0 = 2 := by
    rw [Params.endemicThreshold_eq_div, Params.infectedSurvival_eq]
    norm_num [example₁]
  have h2 : exp 2 < 20 := by
    have h := exp_one_lt_d9
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos 1]
  rw [hC, exp_neg, lt_inv_comm₀ (by norm_num [example₁]) (exp_pos 2)]
  norm_num [example₁]
  linarith

-- So the model has exactly one endemic fixed point.
example : ∃! x, example₁.IsEndemicFixedPoint 0 0 x :=
  example₁.existsUnique_isEndemicFixedPoint le_rfl zero_le_one le_rfl below_threshold

-- Its effective reproducing population is strictly below the disease-free level.
example {x : ℝ × ℝ} (h : example₁.IsEndemicFixedPoint 0 0 x) :
    x.1 + 0 * x.2 < example₁.diseaseFreeLevel :=
  ((h.effective_lt_diseaseFreeLevel_iff le_rfl zero_le_one le_rfl).1).2
    (by norm_num [example₁])

-- Its total population exceeds the disease-free level: an infection-induced hydra effect.
example {x : ℝ × ℝ} (h : example₁.IsEndemicFixedPoint 0 0 x) :
    example₁.diseaseFreeLevel < x.1 + x.2 :=
  h.diseaseFreeLevel_lt_total le_rfl (by norm_num [example₁]) (by norm_num [example₁]) le_rfl

-- The disease-free fixed point is the level `ln(r / d) / b`.
example : example₁.diseaseFreeMap example₁.diseaseFreeLevel = example₁.diseaseFreeLevel :=
  (example₁.diseaseFreeMap_eq_self_iff (example₁.diseaseFreeLevel_pos_iff.2
    (by norm_num [example₁]))).2 rfl

/-- Growth $1$, density dependence $2$, death probability $1/2$ and transmission $1$. -/
private noncomputable def example₂ : Params where
  r := 1
  b := 2
  d := 1 / 2
  β := 1
  r_pos := by norm_num
  b_pos := by norm_num
  d_pos := by norm_num
  d_lt_one := by norm_num
  β_pos := by norm_num

-- With fully fecund infected hosts the page's bound holds, and there is no endemic fixed point.
example (x : ℝ × ℝ) : ¬ example₂.IsEndemicFixedPoint 1 0 x :=
  example₂.not_isEndemicFixedPoint_of_log_lt zero_le_one le_rfl le_rfl (by
    have h := log_two_lt_d9
    norm_num [example₂]
    linarith) x
