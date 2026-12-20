/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.FollicleGrowth
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import WantedExt.Biology.LocalCommonReactionPathWanted

/-!
# Singular-perturbation limits of follicle activation and growth

All three limits concern the linear model, without population feedback. The parameter `ε`
ranges over `Ioi (0 : ℝ≥0)`, so `atBot` denotes approach to zero from above.
The transport model uses continuous maturity rather than discrete stages.

## References

* [C. Bonnet et al., *Multiscale population dynamics in reproductive biology: singular
  perturbation reduction in deterministic and stochastic models* (arXiv:1903.08555v1,
  Propositions 1–3)][bonnet2019multiscale] (not read; unverified).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
open WantedExt.Biology.LocalCommonReactionPathWanted (IsUnitPoissonFamily)

namespace OvarianFollicle

/-- **Uniform limit of the fast follicle compartments.** Take `d ≥ 1` growing or mature
stages, nonnegative rates `f, g` with `f d = 0` and `fᵢ + gᵢ > 0` for `1 ≤ i ≤ d`, and fixed
nonnegative initial data `a`, allowing `a₀ = 0`. For each `ε > 0` let `x ε` solve the rescaled
compartment equations from `a`, with both feedback strengths zero at every stage. As `ε ↓ 0`,
the vector of stages `1,…,d` converges uniformly for `t > η`, for every `η > 0`, to the
corresponding part of `linearProfile`: `a₀ exp(-(f₀ + g₀)t)` times the successive products
of `fⱼ / (fⱼ₊₁ + gⱼ₊₁)` for `0 ≤ j < i`. Uniformity in the finite vector is equivalently
uniformity in the maximum absolute coordinate error.

Source: [C. Bonnet et al., *Multiscale population dynamics in reproductive biology: singular
perturbation reduction in deterministic and stochastic models* (§§1.2–1.4, (6)–(9), (12),
Proposition 1, (15))][bonnet2019multiscale] (not read; unverified). -/
theorem_wanted linear_compartment_limit {d : ℕ} (f g a : Fin (d + 1) → ℝ≥0)
    (x : Ioi (0 : ℝ≥0) → ℝ → Fin (d + 1) → ℝ≥0) :
    (∀ j : Fin d, 0 < f j.succ + g j.succ) →
    (∀ ε, x ε 0 = a ∧ IsCompartmentSolution f g 0 0 0 0 ε.val (x ε)) →
    ∀ η : ℝ, 0 < η → TendstoUniformlyOn (fun ε t (j : Fin d) => x ε t j.succ)
      (fun t j => linearProfile f g (a 0) t j.succ) atBot (Ioi η)

/-- **Uniform limit of the linear maturity transport model.** Let the quiescent pool be
`q(t) = a₀ exp(-(f₀ + g₀)t)` with nonnegative initial size and rates. On `0 < x < 1` let
`f(x) > 0` be the maturation speed and `g(x) ≥ 0` the loss rate. Assume `f(0) > 0` and
integrability of `1/f` and `(g + f')/f` over the maturity interval. As regularity for the
rates in §2.1 take `f` differentiable in the interior and continuous from the right at zero.

For each `ε > 0` take the nonnegative density `ρ` of the linear transport equation
`ε ∂ₜρ = -∂ₓ(fρ) - gρ` in characteristic form. Write `T(z,x) = ∫_z^x 1/f` and
`H(z,x) = exp(-∫_z^x (g + f')/f)`. For `t ≥ 0` and `0 < x < 1`, if `t ≤ ε T(0,x)`,
transport the fixed nonnegative initial profile `a` from the foot `z ∈ [0,x]`, giving
`a(z) H(z,x)` (including `a(0)` at the switch). Here we locate the foot in physical time
by `t = ε T(z,x)`, using the time scale in (20) and the switch in (29). Otherwise the inflow
from the reserve gives `(f₀ / f(0)) q(t - ε T(0,x)) H(0,x)`.

Then for every `η > 0`, as `ε ↓ 0` the density converges uniformly on `t > η`, `0 < x < 1`
to `(f₀ / f(0)) q(t) H(0,x)`.

Source: [C. Bonnet et al., *Multiscale population dynamics in reproductive biology: singular
perturbation reduction in deterministic and stochastic models* (§§2.1–2.3, (20)–(23), (26),
(29), Proposition 2, (31))][bonnet2019multiscale] (not read; unverified). -/
theorem_wanted linear_transport_limit (f₀ g₀ a₀ : ℝ≥0) (f g : ℝ → ℝ) (a : ℝ → ℝ≥0)
    (ρ : Ioi (0 : ℝ≥0) → ℝ → ℝ → ℝ≥0) :
    let q := fun t : ℝ => (a₀ : ℝ) * Real.exp (-((f₀ : ℝ) + g₀) * t)
    let loss := fun y => (g y + deriv f y) / f y
    let travel := fun z x : ℝ => ∫ y in z..x, 1 / f y
    let H := fun z x : ℝ => Real.exp (-(∫ y in z..x, loss y))
    0 < f 0 → ContinuousWithinAt f (Ioi 0) 0 → DifferentiableOn ℝ f (Ioo 0 1) →
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x ∧ 0 ≤ g x) →
    IntervalIntegrable (fun x => 1 / f x) volume 0 1 → IntervalIntegrable loss volume 0 1 →
    (∀ (ε : Ioi (0 : ℝ≥0)) (t : ℝ), 0 ≤ t → ∀ x ∈ Ioo (0 : ℝ) 1,
      if t ≤ (ε.val : ℝ) * travel 0 x then
        ∃ z ∈ Icc 0 x, t = (ε.val : ℝ) * travel z x ∧ (ρ ε t x : ℝ) = (a z : ℝ) * H z x
      else (ρ ε t x : ℝ) = (f₀ : ℝ) / f 0 * q (t - (ε.val : ℝ) * travel 0 x) * H 0 x) →
    ∀ η : ℝ, 0 < η → TendstoUniformlyOn (fun ε (p : ℝ × ℝ) => (ρ ε p.1 p.2 : ℝ))
      (fun p => (f₀ : ℝ) / f 0 * q p.1 * H 0 p.2) atBot (Ioi η ×ˢ Ioo 0 1)

/-- **Fixed-time limits of the linear follicle jump model.** For `d ≥ 1`, take nonnegative
rates with `f d = 0` and `fᵢ + gᵢ > 0` for `1 ≤ i ≤ d`, and nonnegative `a`, allowing `a₀ = 0`.
For each `ε > 0` the measurable count vectors `N` on a probability space start with independent
Poisson counts of means `a₀ / ε, a₁,…,a_d`. They satisfy `IsCountPath` almost surely, driven
by independent standard Poisson processes with right-continuous paths and left limits,
independent of the initial vector. Thus transfers and deaths have per-capita rates `f₀, g₀`
in the reserve and `fᵢ / ε, gᵢ / ε` at every later stage, without feedback.

For each fixed `t > 0`, as `ε ↓ 0`, the rescaled reserve `ε N₀(t)` converges in law to the
constant `a₀ exp(-(f₀ + g₀)t)`. At each stage `1 ≤ i ≤ d` the unscaled count converges in law
to a Poisson variable of mean `linearProfile` at `i`, the same constant times the product of
`fⱼ / (fⱼ₊₁ + gⱼ₊₁)` for `0 ≤ j < i`. These are marginal, not path-space, limits.

Source: [C. Bonnet et al., *Multiscale population dynamics in reproductive biology: singular
perturbation reduction in deterministic and stochastic models* (§§3.1–3.3, (36), (41)–(42),
(44)–(46), Proposition 3)][bonnet2019multiscale] (not read; unverified). -/
theorem_wanted linear_jump_limit {d : ℕ} (f g a : Fin (d + 1) → ℝ≥0)
    {Ω : Ioi (0 : ℝ≥0) → Type*} [m : ∀ ε, MeasurableSpace (Ω ε)]
    (P : (ε : Ioi (0 : ℝ≥0)) → ProbabilityMeasure (Ω ε))
    (N : (ε : Ioi (0 : ℝ≥0)) → ℝ → Ω ε → Fin (d + 1) → ℕ) :
    (∀ j : Fin d, 0 < f j.succ + g j.succ) →
    (∀ ε, (∀ t : ℝ, 0 ≤ t → Measurable (N ε t)) ∧
      iIndepFun (fun i ω => N ε 0 ω i) (P ε) ∧
      (∀ i, HasLaw (fun ω => N ε 0 ω i)
        (poissonMeasure (if i = 0 then a 0 / ε.val else a i)) (P ε)) ∧
      ∃ Y : Fin (d + 1) × Bool → ℝ≥0 → Ω ε → ℕ, IsUnitPoissonFamily (P ε) Y ∧
        IndepFun (N ε 0) (fun ω c s => Y c s ω) (P ε) ∧
        ∀ᵐ ω ∂(P ε : Measure (Ω ε)),
          IsCountPath f g ε (fun c s => Y c s ω) (fun s => N ε s ω)) →
    ∀ t : ℝ, 0 < t →
      TendstoInDistribution (fun ε ω => (ε.val : ℝ) * N ε t ω 0) atBot id
        (fun ε => (P ε : Measure (Ω ε))) (Measure.dirac (linearProfile f g (a 0) t 0 : ℝ)) ∧
      ∀ j : Fin d, TendstoInDistribution (fun ε ω => N ε t ω j.succ) atBot id
        (fun ε => (P ε : Measure (Ω ε))) (poissonMeasure (linearProfile f g (a 0) t j.succ))

end OvarianFollicle
