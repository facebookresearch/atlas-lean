/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.SteppingStone
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# Tests for the stepping-stone estimator

A point-mass prior with the constant likelihood `2`: its power posteriors are the point mass,
the one-step stepping-stone estimate (`K = 1`) has mean `2`, and path sampling applies to it. A
fair coin prior with likelihood `e` on heads and `1` on tails: path sampling gives
`∫_0^1 e^β / (e^β + 1) dβ = log ((e + 1) / 2)`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Sampling
open scoped ENNReal NNReal

namespace CSLibExtTest.MachineLearning.Sampling.SteppingStone

/-- Under a point-mass prior the normalizing constant is a power of the likelihood. -/
example (L : Unit → ℝ) (β : ℝ) : powerNormalizer (Measure.dirac ()) L β = L () ^ β := by
  simp [powerNormalizer]

/-- The constant likelihood `2` on a one-point space. -/
noncomputable def two : Unit → ℝ := fun _ ↦ 2

theorem powerPosterior_two (β : ℝ) :
    powerPosterior (Measure.dirac ()) two β = Measure.dirac () := by
  have h : (fun θ : Unit ↦ ENNReal.ofReal (two θ ^ β / powerNormalizer (Measure.dirac ()) two β))
      = 1 := by
    funext θ
    simp [powerNormalizer, two, div_self (Real.rpow_pos_of_pos two_pos β).ne']
  rw [powerPosterior, h, withDensity_one]

/-- With one step (`β 0 = 0`, `β 1 = 1`) and draws from the prior, the stepping-stone estimate of
the point-mass example has mean `Z_1 = 2`. -/
example : ∫ ω, steppingStoneEstimate two (fun k ↦ (k : ℝ)) 1 3 (fun _ _ (_ : Unit) ↦ ()) ω
    ∂(Measure.dirac ()) = 2 := by
  refine (integral_steppingStoneEstimate (π := Measure.dirac ()) (L := two)
    (β := fun k ↦ (k : ℝ)) (K := 1) (n := 3) (X := fun _ _ (_ : Unit) ↦ ()) measurable_const
    (fun _ ↦ by norm_num [two]) (integrable_const _) (by simp) (by simp)
    (fun k hk ↦ by simp) (by norm_num) (fun _ _ ↦ measurable_const)
    (fun k _ m _ ↦ by rw [powerPosterior_two, Measure.map_const]; simp)
    iIndepFun.of_subsingleton).trans ?_
  simp [powerNormalizer, two]

/-- Path sampling for the point-mass example. -/
example : Real.log (powerNormalizer (Measure.dirac ()) two 1) =
    ∫ b in (0 : ℝ)..1, ∫ θ, Real.log (two θ) ∂(powerPosterior (Measure.dirac ()) two b) :=
  log_powerNormalizer_one measurable_const (fun _ ↦ by norm_num [two]) (integrable_const _)
    (ae_of_all _ fun _ ↦ by norm_num [two]) (by
      simp only [powerPosterior_two, integral_dirac]
      exact intervalIntegrable_const)

/-! ### A fair coin prior -/

/-- The fair coin. -/
noncomputable def coin : Measure Bool :=
  (PMF.ofFintype (fun _ ↦ (2⁻¹ : ℝ≥0∞)) (by simp [ENNReal.mul_inv_cancel])).toMeasure

instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

/-- The likelihood `e` on heads and `1` on tails. -/
noncomputable def lik : Bool → ℝ := fun b ↦ if b then Real.exp 1 else 1

theorem coin_real (b : Bool) : coin.real {b} = 1 / 2 := by
  rw [measureReal_def, coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.ofFintype_apply]
  norm_num

theorem integral_coin (g : Bool → ℝ) : ∫ b, g b ∂coin = (g true + g false) / 2 := by
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool, coin_real, coin_real,
    smul_eq_mul, smul_eq_mul]
  ring

theorem powerNormalizer_coin (β : ℝ) :
    powerNormalizer coin lik β = (Real.exp β + 1) / 2 := by
  rw [powerNormalizer, integral_coin]
  simp [lik, Real.exp_one_rpow]

theorem mean_log_lik (β : ℝ) :
    ∫ b, Real.log (lik b) ∂(powerPosterior coin lik β) = Real.exp β / (Real.exp β + 1) := by
  rw [integral_powerPosterior (measurable_of_finite lik)
    (fun b ↦ by cases b <;> simp [lik, (Real.exp_pos 1).le]), integral_coin,
    powerNormalizer_coin]
  have : Real.exp β + 1 ≠ 0 := by positivity
  simp only [lik, Bool.false_eq_true, ↓reduceIte, Real.exp_one_rpow, Real.log_exp,
    Real.log_one, mul_zero, add_zero, mul_one]
  field_simp

/-- **Path sampling on the fair coin**: `∫_0^1 e^β / (e^β + 1) dβ = log ((e + 1) / 2)`. -/
example : ∫ b in (0 : ℝ)..1, Real.exp b / (Real.exp b + 1) =
    Real.log ((Real.exp 1 + 1) / 2) := by
  have hcont : Continuous fun b : ℝ ↦ Real.exp b / (Real.exp b + 1) :=
    Real.continuous_exp.div (Real.continuous_exp.add continuous_const) fun b ↦ by positivity
  have habs : ∀ b, ∫ θ, |Real.log (lik θ)| ∂(powerPosterior coin lik b) =
      Real.exp b / (Real.exp b + 1) := fun b ↦ by
    rw [← mean_log_lik]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ abs_of_nonneg ?_)
    cases θ <;> simp [lik]
  have h := log_powerNormalizer_one (π := coin) (L := lik) (measurable_of_finite lik)
    (fun b ↦ by cases b <;> simp [lik, (Real.exp_pos 1).le]) (Integrable.of_finite)
    (ae_of_all _ fun b ↦ by cases b <;> simp [lik, Real.exp_pos])
    (by simp only [habs]; exact hcont.intervalIntegrable 0 1)
  simp only [mean_log_lik, powerNormalizer_coin] at h
  exact h.symm

end CSLibExtTest.MachineLearning.Sampling.SteppingStone
