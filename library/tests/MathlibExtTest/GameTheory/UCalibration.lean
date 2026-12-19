/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.UCalibration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the U-calibration error

Over two rounds with outcomes true, then false, the base rate is $1/2$. The forecaster that
always forecasts the base rate has U-calibration error $0$. The forecaster that forecasts $0$ and
then $1$, always wrong, has U-calibration error at least $3/2$ under the quadratic loss, the
negative of the quadratic scoring rule, and at least $9/5$ through the agent of the source's
Theorem 4, who bets on true exactly when the forecast is at least $1/10$; some bounded
best-responding agent attains the U-calibration error. The U-calibration error is nonnegative
and at most twice the horizon, and a deterministic forecaster, given by a Dirac
measure, has expected U-calibration error equal to its U-calibration error.
-/

namespace MathlibExt.GameTheory.UCalibration.Tests

open MathlibExt.GameTheory.ProperScoring MathlibExt.GameTheory.Regret
  MathlibExt.GameTheory.UCalibration MeasureTheory
open scoped unitInterval

/-- The outcomes true, then false. -/
private def y₂ : Fin 2 → Bool := ![true, false]

/-- The forecast `1/2`. -/
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem baseRate_y₂ : baseRate y₂ = half := by
  apply Subtype.ext
  simp only [baseRate, MathlibExt.Probability.Statistics.BernoulliMLE.sampleProportionParam,
    MathlibExt.Probability.Statistics.BernoulliMLE.sampleProportion, half]
  have : (Finset.univ.filter fun t : Fin 2 => y₂ t = true) = {0} := by decide
  rw [this]
  norm_num

/-! ## The base-rate forecaster -/

-- Forecasting the base rate in every round gives U-calibration error `0`.
example : uCalibrationError (fun _ => baseRate y₂) y₂ = 0 := by
  rw [uCalibrationError_eq_iSup_sub_baseRate]
  simp

/-! ## An always-wrong forecaster -/

/-- The forecasts `0`, then `1`. -/
private def wrong : Fin 2 → I := ![0, 1]

/-- The quadratic loss, the negative of the quadratic scoring rule. -/
private noncomputable def quadLoss : ScoringRule Bool := fun q b => -quadraticRule Bool q b

private theorem isBoundedProperLoss_quadLoss : IsBoundedProperLoss quadLoss := by
  refine ⟨?_, fun p b => ?_⟩
  · simpa [quadLoss] using (quadraticRule_isStrictlyProper Bool).1
  · have h0 := unitInterval.nonneg p
    have h1 := unitInterval.le_one p
    cases b <;>
      simp only [quadLoss, quadraticRule, forecastReport_eq, Fintype.sum_bool, Bool.false_eq_true,
        ↓reduceIte] <;>
      constructor <;> nlinarith

-- Under the quadratic loss the regret is `3/2`, so the U-calibration error is at least `3/2`.
example : 3 / 2 ≤ uCalibrationError wrong y₂ := by
  have h := le_ciSup (bddAbove_range_lossRegret wrong y₂) ⟨quadLoss, isBoundedProperLoss_quadLoss⟩
  have hr : lossRegret quadLoss wrong y₂ = 3 / 2 := by
    rw [lossRegret_eq_sub_baseRate isBoundedProperLoss_quadLoss.1, baseRate_y₂]
    simp [quadLoss, quadraticRule, forecastReport_eq, wrong, y₂, half, Fin.sum_univ_two]
    norm_num
  exact hr ▸ h

/-- The agent of the source's Theorem 4: action `0` bets on false, action `1` on true, at 9-to-1
odds. -/
private noncomputable def bettor (a : Fin 2) (x : Bool) : ℝ :=
  if a = 0 then (if x then -9 / 10 else 1 / 10) else (if x then 9 / 10 else -1 / 10)

/-- The bettor bets on true exactly when the forecast is at least `1/10`. -/
private noncomputable def bet (p : I) : Fin 2 := if (1 : ℝ) / 10 ≤ p then 1 else 0

private theorem isBestResponse_bet : IsBestResponse bettor bet := by
  rw [isBestResponse_iff]
  intro p b
  have h0 := unitInterval.nonneg p
  have h1 := unitInterval.le_one p
  by_cases h : (1 : ℝ) / 10 ≤ p
  · have ha : bet p = 1 := by
      simp only [bet, ite_eq_left_iff, not_le]
      intro h'
      linarith
    rw [ha]
    fin_cases b
    · norm_num [bettor]
      linarith
    · norm_num [bettor]
  · have ha : bet p = 0 := by
      simp only [bet, ite_eq_right_iff]
      intro h'
      exact absurd h' h
    rw [ha]
    fin_cases b
    · norm_num [bettor]
    · norm_num [bettor]
      linarith

-- The bettor loses `9/5` against its best fixed action, so the U-calibration error is at least
-- `9/5`.
private theorem nine_fifths_le : 9 / 5 ≤ uCalibrationError wrong y₂ := by
  have h := externalRegret_le_uCalibrationError bettor bet
    (fun b x => by fin_cases b <;> cases x <;> norm_num [bettor, abs_le]) isBestResponse_bet
    wrong y₂
  have hbet0 : bet (wrong 0) = 0 := by norm_num [bet, wrong]
  have hbet1 : bet (wrong 1) = 1 := by norm_num [bet, wrong]
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun b => -∑ t, bettor b (y₂ t)) = -(4 / 5) := by
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq ?_)
      (Finset.le_inf' _ _ fun b _ => ?_)
    · norm_num [bettor, y₂, Fin.sum_univ_two]
    · fin_cases b <;> norm_num [bettor, y₂, Fin.sum_univ_two]
  rw [externalRegret_single, hinf, Fin.sum_univ_two, hbet0, hbet1] at h
  norm_num [bettor, y₂] at h
  exact h

-- Some bounded best-responding agent attains the U-calibration error, so it loses at least
-- `9/5` against its best fixed action.
example : ∃ (n : ℕ) (u : Fin (n + 1) → Bool → ℝ) (a : I → Fin (n + 1)),
    (∀ b x, |u b x| ≤ 1) ∧ IsBestResponse u a ∧
      9 / 5 ≤ externalRegret (fun t => Pi.single (a (wrong t)) 1) (fun t b => -u b (y₂ t)) := by
  obtain ⟨⟨n, u, a, hu, ha, h⟩, -⟩ := isGreatest_agentRegret_uCalibrationError wrong y₂
  exact ⟨n, u, a, hu, ha, h ▸ nine_fifths_le⟩

/-! ## Bounds and the expectation -/

example (p : Fin 2 → I) : 0 ≤ uCalibrationError p y₂ ∧ uCalibrationError p y₂ ≤ 4 := by
  refine ⟨uCalibrationError_nonneg p y₂, ?_⟩
  have := uCalibrationError_le p y₂
  norm_num at this
  exact this

-- A deterministic forecaster: the expectation against a Dirac measure is the error itself.
example (p : Fin 2 → I) :
    expectedUCalibrationError (Measure.dirac p) y₂ = uCalibrationError p y₂ := by
  simp [expectedUCalibrationError, integral_dirac]

end MathlibExt.GameTheory.UCalibration.Tests
