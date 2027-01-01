/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bayesian.PredictionGain
import Mathlib.Tactic

/-!
# Tests for the information gain, prediction gain and pseudo-count of a Bayesian mixture

* Two coins with biases `1/4` and `3/4` under the uniform belief, whose predictions do not change
  after the observation: the mixture probability is `ξ = 1/2`, the posterior one is `ξ' = 5/8`,
  the pseudo-count is `N = 3/2`, and the information gain, the prediction gain `log (5/4)`,
  `log (1 + 1/N) = log (5/3)`, `1/N` and `1/√N` are ordered as the theorem says.
* A model that gives the event probability `0`: with `ρ = ρ' = (1, 0)`, the information gain is at
  most `log 2`, and `ξ' = 1`, so there is no pseudo-count.
* A single model whose prediction does not change: the information gain and the prediction gain
  are both `0`.
-/

open MeasureTheory InformationTheory
open Cslib.MachineLearning.Bayesian.PredictionGain

namespace CSLibExtTest.MachineLearning.Bayesian.PredictionGain

/-! ### Two coins -/

-- The uniform belief over the two coins.
private noncomputable def coins : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coins := ⟨by
  rw [coins, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

-- The probability that each coin shows heads.
private noncomputable def bias : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4

private theorem integral_coins (f : Bool → ℝ) : ∫ b, f b ∂coins = (f true + f false) / 2 := by
  rw [coins, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private theorem xi_coins : ∫ b, bias b ∂coins = 1 / 2 := by
  rw [integral_coins]
  norm_num [bias]

private theorem xi'_coins : ∫ b, bias b ∂mixturePosterior coins bias = 5 / 8 := by
  rw [integral_mixturePosterior coins (measurable_of_finite _)
    (fun b => by cases b <;> norm_num [bias]), xi_coins, integral_coins]
  norm_num [bias]

-- The belief and the two predictions of the theorem, with `ξ = 1/2`, `ξ' = 5/8` and `N = 3/2`.
example :
    klDiv (mixturePosterior coins bias) coins ≤ ENNReal.ofReal (Real.log (5 / 4)) ∧
      Real.log (5 / 8) - Real.log (1 / 2) ≤ Real.log (5 / 3) ∧
      Real.log (5 / 3) ≤ 1 / (3 / 2) ∧ Real.log (5 / 3) ≤ 1 / Real.sqrt (3 / 2) := by
  have h := informationGain_le_predictionGain coins (ρ := bias) (ρ' := bias)
    (measurable_of_finite _) (measurable_of_finite _) (fun b => by cases b <;> norm_num [bias])
    (fun _ => le_rfl) (fun b => by cases b <;> norm_num [bias]) (by rw [xi_coins]; norm_num)
  simp only [xi_coins, xi'_coins] at h
  obtain ⟨-, ⟨hIG, -⟩, hN⟩ := h
  obtain ⟨-, h1, h2, h3⟩ := hN (by norm_num) (by norm_num)
  have e : (1 : ℝ) / 2 * (1 - 5 / 8) / (5 / 8 - 1 / 2) = 3 / 2 := by norm_num
  have e' : (1 : ℝ) + 1 / (3 / 2) = 5 / 3 := by norm_num
  have eS : (∫ b, bias b ^ 2 ∂coins) / (1 / 2) ^ 2 = 5 / 4 := by
    rw [integral_coins (fun b => bias b ^ 2)]
    norm_num [bias]
  rw [e, e'] at h1 h2 h3
  rw [eS] at hIG
  exact ⟨hIG, h1, h2, h3⟩

-- The prediction gain is `log (5/4)`, strictly positive.
example : 0 < Real.log (5 / 8) - Real.log (1 / 2) := by
  rw [← Real.log_div (by norm_num) (by norm_num)]
  exact Real.log_pos (by norm_num)

/-! ### A model that excludes the event -/

-- The first model gives the event probability `1`, the second one `0`.
private noncomputable def certain : Bool → ℝ := fun b => if b then 1 else 0

-- The information gain is at most `log 2`, and the posterior probability of the event is `1`.
example : klDiv (mixturePosterior coins certain) coins ≤ ENNReal.ofReal (Real.log 2) ∧
    ∫ b, certain b ∂mixturePosterior coins certain = 1 := by
  have hξ : ∫ b, certain b ∂coins = 1 / 2 := by
    rw [integral_coins]
    norm_num [certain]
  have h := (informationGain_le_predictionGain coins (ρ := certain) (ρ' := certain)
    (measurable_of_finite _) (measurable_of_finite _)
    (fun b => by cases b <;> norm_num [certain]) (fun _ => le_rfl)
    (fun b => by cases b <;> norm_num [certain]) (by rw [hξ]; norm_num)).2.1.1
  have eS : (∫ b, certain b ^ 2 ∂coins) / (1 / 2) ^ 2 = 2 := by
    rw [integral_coins (fun b => certain b ^ 2)]
    norm_num [certain]
  rw [hξ, eS] at h
  refine ⟨h, ?_⟩
  rw [integral_mixturePosterior coins (measurable_of_finite _)
    (fun b => by cases b <;> norm_num [certain]), hξ, integral_coins]
  norm_num [certain]

/-! ### A single model -/

-- With one model whose prediction does not change, the information gain is `0`, and so is the
-- prediction gain.
example {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    klDiv (mixturePosterior (Measure.dirac ()) fun _ => r) (Measure.dirac ()) = 0 ∧
      Real.log (∫ _, r ∂mixturePosterior (Measure.dirac ()) fun _ => r) -
        Real.log (∫ _ : Unit, r ∂Measure.dirac ()) = 0 := by
  have hξ : ∫ _ : Unit, r ∂Measure.dirac () = r := by simp
  have hξ' : ∫ _, r ∂mixturePosterior (Measure.dirac ()) (fun _ => r) = r := by
    rw [integral_mixturePosterior _ measurable_const (fun _ => hr.le), hξ]
    simp [hr.ne']
  have h := (informationGain_le_predictionGain (Measure.dirac ()) (ρ := fun _ => r)
    (ρ' := fun _ => r) measurable_const measurable_const (fun _ => hr.le) (fun _ => le_rfl)
    (fun _ => hr1) (by rw [hξ]; exact hr)).2.1
  have eS : (∫ _ : Unit, r ^ 2 ∂Measure.dirac ()) / r ^ 2 = 1 := by
    rw [integral_dirac, div_self (pow_ne_zero 2 hr.ne')]
  simp only [hξ, eS, Real.log_one, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
  rw [hξ, hξ', sub_self]
  exact ⟨h.1, rfl⟩

end CSLibExtTest.MachineLearning.Bayesian.PredictionGain
