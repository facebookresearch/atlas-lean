/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace WantedExt.Biology.PopulationFokkerPlanckWanted

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The extension of a density $p$ past the threshold $\theta$: $p(v)$ for $v \le \theta$, and
$p(\theta) + (v - \theta)\, p'(\theta^-)$ for $v > \theta$, with $p'(\theta^-)$ the left
derivative at $\theta$, taken to be $0$ when it does not exist. -/
noncomputable def extendDensity (θ : ℝ) (p : ℝ → ℝ) (v : ℝ) : ℝ :=
  if v ≤ θ then p v else p θ + (v - θ) * derivWithin p (Iic θ) θ

/-- The Ornstein–Uhlenbeck drift $b(x) = (V_L + \mu - x)/\tau$ on the real line (one coordinate),
with time constant $\tau$, leak potential $V_L$ and mean input $\mu$. -/
noncomputable def ouDrift (τ VL μ : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ => (VL + μ - x 0) / τ

/-- The probability flux
$J(v) = \frac{V_L + \mu - v}{\tau}\, p(v) - \frac{\sigma^2}{2\tau}\, p'(v)$ of a density $p$,
where $p$ is first extended past $\theta$ as in `extendDensity`, so that at $v = \theta$ the
derivative is the left derivative. -/
noncomputable def populationFlux (τ VL θ μ σ : ℝ) (p : ℝ → ℝ) (v : ℝ) : ℝ :=
  MathlibExt.Probability.FokkerPlanck.flux (σ ^ 2 / (2 * τ)) (ouDrift τ VL μ)
    (fun x => extendDensity θ p (x 0)) (fun _ => v) 0

/-- The stationary profile $\frac{2 q \tau}{\sigma} e^{-x^2} \int_x^y H(u - r)\, e^{u^2}\, du$ with
delayed-reset rate $q$, where $x = (v - V_L - \mu)/\sigma$, $y = (\theta - V_L - \mu)/\sigma$,
$r = (V_r - V_L - \mu)/\sigma$, and $H$ is the Heaviside step with $H(0) = 1$. -/
noncomputable def stationaryProfile (τ VL θ Vr μ σ q v : ℝ) : ℝ :=
  (2 * q * τ / σ) * Real.exp (-((v - VL - μ) ^ 2) / σ ^ 2) *
    ∫ u in ((v - VL - μ) / σ)..((θ - VL - μ) / σ),
      (Ici ((Vr - VL - μ) / σ)).indicator (fun _ => (1 : ℝ)) u * Real.exp (u ^ 2)

/-- **Population Fokker–Planck equation for leaky integrate-and-fire neurons.**
In the mean-field and diffusion approximations, the interspike dynamics are
`dV = (VL + μ(t) - V) / τ dt + σ(t) / sqrt(τ) dW`.
The first two kick moments give `μ ∝ meanKick * N * Q` and
`σ² ∝ meanSqKick * N * Q`; `hstats` records the proportionality constants.
The small-kick limit with `N J²` fixed is the modeling approximation underlying
`hbalance`, not a convergence assertion about finite spiking networks.

`hbalance` is the weak forward balance for the Ornstein–Uhlenbeck generator:
threshold crossings remove mass at rate `Q(t)` and insert it at `Vr` at rate
`Q(t - tref)`. Its point evaluations represent Dirac masses, not indicator densities.
From this balance the active density satisfies the Fokker–Planck operator away
from reset, and the flux equation distributionally on `V < θ`, with absorbing
threshold, threshold firing flux, and active-plus-refractory mass one.
For constant input statistics and a stationary density, the profile is
`stationaryProfile`, the displayed Heaviside-integral formula.

The nondegenerate diffusion hypothesis is `σ(t) > 0`. Classical interpretation
uses continuity, spatial `C²` regularity away from reset, a left threshold derivative,
and differentiation under the voltage integrals. Spatial `C²` regularity across
reset is not required. Integrability and the two lower-tail limits make the
boundary at minus infinity harmless. The rate has history on `[-tref, 0]`, and
`hnorm` normalizes the initial active and refractory populations together.

Sources: G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston,
"The dynamic brain: from spiking neurons to neural masses and cortical fields",
PLoS Computational Biology 4(8) (2008), e1000092, "Mean-Field Models",
https://doi.org/10.1371/journal.pcbi.1000092;
N. Brunel and V. Hakim, "Fast global oscillations in networks of integrate-and-fire
neurons with low firing rates", Neural Computation 11 (1999), 1621–1671,
https://doi.org/10.1162/089976699300016179. -/
public theorem_wanted lif_fokkerPlanck
    (N : ℕ) (hN : 0 < N) (τ VL θ Vr tref : ℝ)
    (hτ : 0 < τ) (hreset : Vr < θ) (href : 0 ≤ tref)
    (meanKick meanSqKick driftScale noiseScale : ℝ)
    (hmoment : 0 ≤ meanSqKick) (hscale : 0 < driftScale ∧ 0 < noiseScale)
    (μ σ Q : ℝ → ℝ) (p pt : ℝ → ℝ → ℝ)
    (hstats : ∀ t : ℝ, 0 ≤ t →
      μ t = driftScale * meanKick * (N : ℝ) * Q t ∧
      σ t ^ 2 = noiseScale * meanSqKick * (N : ℝ) * Q t)
    (hσ : ∀ t : ℝ, 0 ≤ t → 0 < σ t)
    (hQ : ContinuousOn Q (Ici (-tref)) ∧ ∀ t ∈ Ici (-tref), 0 ≤ Q t)
    (hp : ∀ t : ℝ, 0 ≤ t →
      ContinuousOn (fun v => p v t) (Iic θ) ∧
      ContDiffOn ℝ 2 (fun v => p v t) (Iio θ \ {Vr}) ∧
      DifferentiableWithinAt ℝ (fun v => p v t) (Iic θ) θ ∧
      ContinuousOn (fun v => pt v t) (Iio θ) ∧
      ∀ v ∈ Iio θ, 0 ≤ p v t)
    (htime : ∀ (v t : ℝ), v < θ → 0 ≤ t →
      HasDerivWithinAt (fun s => p v s) (pt v t) (Ici 0) t)
    (hint : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun v => p v t) (Iio θ) ∧
      IntegrableOn (fun v => v * p v t) (Iio θ) ∧
      IntegrableOn (fun v => pt v t) (Iio θ))
    (htail : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun v => p v t) atBot (𝓝 0) ∧
      Tendsto (fun v => v * p v t) atBot (𝓝 0))
    (hmassDiff : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s)
        (∫ v in Iio θ, pt v t) (Ici 0) t)
    (htestDiff : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s * φ v)
        (∫ v in Iio θ, pt v t * φ v) (Ici 0) t)
    (hbalance : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ v in Iio θ, pt v t * φ v) =
        (∫ v in Iio θ, p v t *
          ((VL + μ t - v) / τ * deriv φ v +
            (σ t ^ 2 / (2 * τ)) * deriv (deriv φ) v)) +
          Q (t - tref) * φ Vr - Q t * φ θ)
    (hnorm : (∫ v in Iio θ, p v 0) + (∫ u in (-tref)..0, Q u) = 1) :
    (∀ (t v : ℝ), 0 ≤ t → v < θ → v ≠ Vr →
      pt v t = MathlibExt.Probability.FokkerPlanck.fokkerPlanckOp
        (σ t ^ 2 / (2 * τ)) (ouDrift τ VL (μ t))
        (fun x => extendDensity θ (fun w => p w t) (x 0)) (fun _ => v) ∧
      pt v t = (σ t ^ 2 / (2 * τ)) * deriv (deriv (fun w => p w t)) v +
        deriv (fun w => ((w - VL - μ t) / τ) * p w t) v) ∧
    (∀ (t v : ℝ), 0 ≤ t → v < θ → v ≠ Vr →
      populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v =
        -((v - VL - μ t) / τ) * p v t -
          (σ t ^ 2 / (2 * τ)) * deriv (fun w => p w t) v) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Iio θ →
      IntegrableOn (fun v =>
        populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v * deriv φ v) (Iio θ) ∧
      (∫ v in Iio θ, pt v t * φ v) =
        (∫ v in Iio θ,
          populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v * deriv φ v) +
            Q (t - tref) * φ Vr) ∧
    (∀ (t : ℝ), 0 ≤ t →
      p θ t = 0 ∧
      Q t = populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) θ ∧
      Q t = -(σ t ^ 2 / (2 * τ)) * derivWithin (fun v => p v t) (Iic θ) θ) ∧
    (∀ (t : ℝ), 0 ≤ t →
      (∫ v in Iio θ, p v t) + (∫ u in (t - tref)..t, Q u) = 1) ∧
    (∀ (μ₀ σ₀ q : ℝ), 0 < σ₀ →
      (∀ t : ℝ, 0 ≤ t → μ t = μ₀ ∧ σ t = σ₀ ∧ Q t = q) →
      (∀ (v t : ℝ), v ≤ θ → 0 ≤ t → p v t = p v 0) →
      ∀ v : ℝ, v < θ → p v 0 = stationaryProfile τ VL θ Vr μ₀ σ₀ q v)

end WantedExt.Biology.PopulationFokkerPlanckWanted
