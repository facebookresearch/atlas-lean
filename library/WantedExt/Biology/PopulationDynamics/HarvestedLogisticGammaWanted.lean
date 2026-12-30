/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.HarvestedLogisticGamma
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The harvested stochastic logistic model: the explicit solution and extinction

The two probabilistic statements of the page for the model of
`Domains.Biology.PopulationDynamics.HarvestedLogisticGamma`: the process given by the
source's explicit formula solves the rescaled equation `dY = Y(1 − Y) dτ + γ Y dB`, in the
sense of the martingale problem for the generator
`L f y = y(1 − y) f'(y) + (γ²/2) y² f''(y)`, and is unique in law; and when `γ² > 2` that
process tends to `0` almost surely.

Everything else the page states — the Gamma stationary density, its normalisation,
its uniqueness among zero-flux solutions, the non-existence for `γ² ≥ 2`, the mode and the
behaviour near the origin — is **proved** in the `Domains` module.

## References

* A. Tesfay, D. Tesfay, J. Brannan and J. Duan, "A logistic-harvest model with Allee effect
  under multiplicative noise", *Stochastics and Dynamics* 21 (2021), 2150044,
  <https://doi.org/10.1142/S0219493721500441>; read in arXiv:2008.01692v1, Section 3.2,
  equations (3.4)–(3.8) (the explicit solution) and Section 3.3, Theorem 1.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

open Domains.Biology.PopulationDynamics.HarvestedLogisticGamma

@[expose] public section

namespace WantedExt.Biology.PopulationDynamics.HarvestedLogisticGammaWanted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The explicit process** of the source: with `B` a Brownian motion,

`Y_τ = y₀ exp((1 − γ²/2)τ + γ B_τ) / (1 + y₀ ∫₀^τ exp((1 − γ²/2)s + γ B_s) ds)`.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.2, equations (3.4)–(3.8) (arXiv:2008.01692v1). -/
noncomputable def explicitProcess (gamma y0 : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  y0 * Real.exp ((1 - gamma ^ 2 / 2) * t + gamma * B t ω) /
    (1 + y0 * ∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp ((1 - gamma ^ 2 / 2) * s + gamma * B (Real.toNNReal s) ω))

/-- **The martingale problem** for the rescaled equation on `(0, ∞)`: the process is positive
with continuous paths and adapted, and for every twice continuously differentiable test
function of compact support in `(0, ∞)` the compensated process `f(Y_t) − ∫₀^t L f(Y_s) ds`
is a martingale.

Compact support in `(0, ∞)` keeps the problem well posed although the diffusion coefficient
grows quadratically, as in the other martingale-problem statements of this repository.
Continuity of the paths is part of the problem, as in the repository's `IsDiffusion`: the
localisation by the exit times of `[1/n, n]` behind the uniqueness statement needs it.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, *Stoch. Dyn.* 21 (2021), 2150044,
Section 3.2 (arXiv:2008.01692v1). -/
def IsMartingaleSolution (gamma : ℝ) (prob : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t ω, 0 < Y t ω) ∧ (∀ ω, Continuous fun t : ℝ≥0 => Y t ω) ∧ Adapted ℱ Y ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
      Martingale (fun t ω => f (Y t ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), generator gamma f (Y (Real.toNNReal s) ω)) ℱ prob

/-- **The explicit formula solves the equation** (item 1). For `γ > 0` and `y₀ > 0`, the
process `explicitProcess` driven by an `ℱ`-Brownian motion with continuous paths started at
`0` is positive, starts at `y₀` and solves the martingale problem for the generator of
`dY = Y(1 − Y) dτ + γ Y dB`; and **the law of each `Y_t`** is determined: any solution of the
martingale problem started at `y₀` has the same time-`t` law.

The driver is an `ℱ`-Brownian motion — its increments after `s` are independent of `ℱ s` —
since adaptedness alone would admit the constant filtration, under which every martingale is
almost surely constant. The pathwise hypotheses `B 0 = 0` and continuity pin the continuous
version, so that the time integral is adapted and the process starts at `y₀` everywhere, not
merely almost surely. Uniqueness is stated at the level of the **one-dimensional time-`t`
laws**, which is what the conclusion gives; it renders the source's pathwise uniqueness
through Yamada–Watanabe.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, "A logistic-harvest model with Allee
effect under multiplicative noise", *Stochastics and Dynamics* 21 (2021), 2150044,
https://doi.org/10.1142/S0219493721500441, Section 3.2, equations (3.4)–(3.8)
(arXiv:2008.01692v1). -/
theorem_wanted explicitProcess_isMartingaleSolution {gamma y0 : ℝ} (hγ : 0 < gamma)
    (hy0 : 0 < y0) (prob : Measure Ω) [IsProbabilityMeasure prob] (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B prob) (hBad : Adapted ℱ B)
    (hB0 : ∀ ω, B 0 ω = 0) (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) prob) :
    IsMartingaleSolution gamma prob ℱ (explicitProcess gamma y0 B) ∧
      (∀ ω, explicitProcess gamma y0 B 0 ω = y0) ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, IsMartingaleSolution gamma prob ℱ Y → (∀ ω, Y 0 ω = y0) →
        ∀ t : ℝ≥0, Measure.map (Y t) prob
          = Measure.map (explicitProcess gamma y0 B t) prob

/-- **Extinction for `γ² > 2`** (item 2). For the process given by the explicit solution, the
population tends to `0` almost surely.

Source: A. Tesfay, D. Tesfay, J. Brannan and J. Duan, "A logistic-harvest model with Allee
effect under multiplicative noise", *Stochastics and Dynamics* 21 (2021), 2150044,
https://doi.org/10.1142/S0219493721500441, Section 3.3, Theorem 1 (arXiv:2008.01692v1). -/
theorem_wanted tendsto_explicitProcess_zero_of_gt {gamma y0 : ℝ} (hγ : 2 < gamma ^ 2)
    (hy0 : 0 < y0) (prob : Measure Ω) [IsProbabilityMeasure prob]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B prob) :
    ∀ᵐ ω ∂prob, Tendsto (fun t : ℝ≥0 => explicitProcess gamma y0 B t ω) atTop (𝓝 0)

end WantedExt.Biology.PopulationDynamics.HarvestedLogisticGammaWanted
