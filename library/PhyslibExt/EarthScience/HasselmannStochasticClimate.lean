/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.OrnsteinUhlenbeckSDE

/-!
# Hasselmann's stochastic climate model

The climate temperature anomaly `T` of Hasselmann's model obeys `C dT = -λ T dt + σ dW`: a slow
reservoir of heat capacity `C` with linear radiative damping `λ`, driven by white-noise weather
forcing of amplitude `σ`. Its noise is additive, so the equation is solved path by path: `T` is
the pathwise Langevin solution `ouPathSolution` with mean-reversion rate `λ / C` and noise
amplitude `σ / C`. For `C > 0` and `λ > 0`, a centred Gaussian start independent of the
Brownian motion and of variance `σ² / (2 C λ)` makes this a stationary Ornstein–Uhlenbeck
process.

## i. Overview

The integral equations follow from `ProbabilityTheory.ouPathSolution_integral_eq` on every
continuous path, and stationarity from
`ProbabilityTheory.IsBrownianReal.isStationaryOrnsteinUhlenbeck_ouPathSolution`, since
`(σ / C)² / (2 (λ / C)) = σ² / (2 C λ)`.

## ii. Key results

- `EarthScience.hasselmann_stochasticClimateModel`: the model's integral equations and its
  stationary Gaussian start.

## iii. Table of contents

- A. The model

## iv. References

- K. Hasselmann, *Stochastic climate models Part I. Theory*, Tellus 28(6) (1976), 473–485
  (as cited on the page).
- C. Frankignoul and K. Hasselmann, *Stochastic climate models, Part II*, Tellus 29(4) (1977),
  289–305 (as cited on the page).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace EarthScience

/-!
## A. The model
-/

/-- **Hasselmann stochastic climate model.** Let `C > 0` be the effective heat capacity of the
slow climate component, `lam > 0` the linear radiative damping coefficient (relaxation rate
`γ = lam / C`), `σ` the weather-forcing noise amplitude (any real number), `B` a standard
Brownian motion (`IsBrownianReal B P`) and `X₀` an initial anomaly. Let
`x t ω = ouPathSolution (lam / C) (σ / C) (X₀ ω) (u ↦ B u ω) t` be the pathwise Langevin
solution with mean-reversion rate `γ` and noise amplitude `σ / C`, and `T t = x t` for `t ≥ 0`.
Then:
1. `T 0 = X₀`;
2. on every outcome whose Brownian path is continuous, for every `t ≥ 0`, `T` solves the
   model's equation `C dT = -lam T dt + σ dW` in integral form,
   `C T t = C X₀ - lam ∫₀ᵗ T + σ (B t - B 0)`, equivalently
   `T t = X₀ - γ ∫₀ᵗ T + (σ / C) (B t - B 0)`, the pathwise Langevin equation of an
   Ornstein–Uhlenbeck process with rate `γ` and amplitude `σ / C`;
3. if `X₀ ~ N(0, σ² / (2 C lam))` is independent of `B`, then `T` is a stationary
   Ornstein–Uhlenbeck process with rate `γ` and amplitude `σ / C`.

Source: K. Hasselmann, *Stochastic climate models Part I. Theory*, Tellus 28(6) (1976),
473–485, and C. Frankignoul and K. Hasselmann, *Stochastic climate models, Part II*, Tellus 29(4)
(1977), 289–305 (both as cited on the page). The three facts are derived here. -/
theorem hasselmann_stochasticClimateModel {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {C lam : ℝ} (hC : 0 < C)
    (hlam : 0 < lam) (σ : ℝ) (X₀ : Ω → ℝ) :
    let x : ℝ → Ω → ℝ := fun t ω ↦
      ouPathSolution (lam / C) (σ / C) (X₀ ω) (fun u ↦ B (Real.toNNReal u) ω) t
    let T : ℝ≥0 → Ω → ℝ := fun t ω ↦ x t ω
    (∀ ω, T 0 ω = X₀ ω) ∧
      (∀ ω, Continuous (fun u ↦ B (Real.toNNReal u) ω) → ∀ t : ℝ≥0,
        C * T t ω = C * X₀ ω - lam * (∫ s in (0 : ℝ)..t, x s ω) + σ * (B t ω - B 0 ω) ∧
        T t ω = X₀ ω - lam / C * (∫ s in (0 : ℝ)..t, x s ω) + σ / C * (B t ω - B 0 ω)) ∧
      (HasLaw X₀ (gaussianReal 0 (σ ^ 2 / (2 * C * lam)).toNNReal) P →
        IndepFun X₀ (fun ω t ↦ B t ω) P →
        IsStationaryOrnsteinUhlenbeck (lam / C) (σ / C) T P) := by
  intro x T
  refine ⟨fun ω => by simp [T, x, ouPathSolution], fun ω hw t => ?_, fun hX₀ hind => ?_⟩
  · have h := ouPathSolution_integral_eq (lam / C) (σ / C) (X₀ ω) hw t
    simp only [Real.toNNReal_coe, Real.toNNReal_zero] at h
    have hT : T t ω = ouPathSolution (lam / C) (σ / C) (X₀ ω)
        (fun u ↦ B (Real.toNNReal u) ω) t := rfl
    refine ⟨?_, by rw [hT]; exact h⟩
    rw [hT, h]
    field_simp
    ring
  · have hvar : (σ / C) ^ 2 / (2 * (lam / C)) = σ ^ 2 / (2 * C * lam) := by
      field_simp
    exact hB.isStationaryOrnsteinUhlenbeck_ouPathSolution (div_pos hlam hC) (σ / C)
      (by rwa [hvar]) hind

end EarthScience
