/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.SeasonalHoneyBeeColony
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Allee thresholds and seasonal persistence in the honey bee colony model

The constant-rate and seasonal thresholds concern the adult-only equation. The stability
criteria compare solutions at the same times, both for the scalar equation and for the
mite-free trajectory in the coupled system. Only nonnegative times enter the comparisons
and periodicity conditions.
-/

public section

namespace WantedExt.Biology.SeasonalHoneyBeeColonyWanted

open Domains.Biology.Ecology.SeasonalHoneyBeeColony
open Filter
open scoped Topology

/-- **Allee threshold and seasonal persistence bounds for honey bee colony growth.**
Let the mean egg-laying rate `r₀`, adult mortality `d`, half-saturation constant `K`, and
season length `γ` (in days) be positive, and let the peak phase `ψ` be real. A colony's
nonnegative rescaled adult population solves `u' = r(t) f(u) - d u` for `t ≥ 0`, with
`r(t) = r₀(1 + ε cos(2π(t - ψ)/γ))` and `f(u) = u²/(K + u²)`. Derivatives at zero are
right derivatives. Write `R = 2d√K`. For `r ≥ R`, the two roots of `d u² - r u + dK = 0` are
exactly `u±(r) = (r ± √(r² - 4d²K))/(2d)`.

For constant laying (`ε = 0`), if `r₀ < R` every solution converges to zero. If `r₀ > R`,
`u₋(r₀)` and `u₊(r₀)` are the two ordered positive equilibria, and solutions below
`u₋(r₀)` tend to zero while solutions above it tend to `u₊(r₀)`. No basin conclusion is
stated at an initial value equal to the threshold.

For seasonal laying (`0 < ε < 1`), put `r_M = r₀(1 + ε)` and `r_m = r₀(1 - ε)`.
If `r_M ≤ R`, every solution converges to zero. If `r_m ≥ R` and `u(0) > u₋(r_m)`, then
`u₋(r_m) < liminf u ≤ limsup u < u₊(r_M)` as `t → ∞`. Liminf and limsup are taken in the
extended reals, so the strict upper bound implies finiteness. When `r₀ < R`, the critical
intensity `ε_c = R/r₀ - 1` is positive and `ε ≤ ε_c` is equivalent to `r_M ≤ R`, so every
solution tends to zero under this intensity bound. When `r₀ > R`, `ε ≤ 1 - R/r₀` is equivalent
to `r_m ≥ R` and gives the persistence bounds above for `u(0) > u₋(r_m)`. The source does not
prove these comparisons.

Periodicity means `u*(t + γ) = u*(t)` for `t ≥ 0`. Stability means that for every `η > 0`
some `δ > 0` works for all nonnegative solutions of the same equation: distance less than `δ`
at time zero implies distance less than `η` at each `t ≥ 0`, without shifting time. Use
absolute distance for bees alone and the maximum of the two component distances with mites.
For a positive `γ`-periodic solution `u*`, let `B = ∫₀^γ (r(t) f'(u*(t)) - d) dt`,
where `f'(u) = 2Ku/(K + u²)²` is the derivative of `f`. The solution is Lyapunov stable if
`B < 0` and is not Lyapunov stable if `B > 0`.
For the coupled model, subtract `g(u)v` from the bee equation and set
`v' = (g(u) - d_m)v`, with `g(u) = ωu/(1+u)` and real coefficients `ω` and `d_m`.
The mite-free solution `(u*, 0)` has the same period and is Lyapunov stable among
nonnegative bee and mite populations if both `B < 0` and `∫₀^γ (g(u*(t))-d_m) dt < 0`.

Sources: J. Chen, J. O. Rodriguez Rincon, G. DeGrandi-Hoffman, J. Fewell, J. Harrison and
Y. Kang, *Impacts of seasonality and parasitism on honey bee population dynamics*,
J. Math. Biol. 87 (2023), article 19, doi:10.1007/s00285-023-01952-2, Proposition 1 and
Theorems 2, 3 and 6, with their proofs in Appendix A. In the authors' arXiv:2306.13300 copy, see
Models (3)–(4) and the displayed roots (p. 6), Proposition 1 (p. 6), and Theorems 2 (p. 8),
3 (p. 9), and 6 (p. 13). The source does not prove the cases `r_M = R` and `r_m = R`, or the
strict lower bound on `liminf u`. The source does not prove the mite clause for negative `ω` or
`d_m`. -/
theorem_wanted allee_threshold_and_seasonal_persistence (p : Parameters)
    (hr : 0 < p.meanRate) (hd : 0 < p.mortality) (hK : 0 < p.halfSaturation)
    (hγ : 0 < p.seasonLength) :
    let R := criticalRate p
    let low := lowerRoot p p.meanRate
    let high := upperRoot p p.meanRate
    let peak := peakRate p
    let trough := troughRate p
    let extinction := ∀ u, IsBeeSolution p u → Tendsto u atTop (nhds 0)
    let persistence := ∀ u, IsBeeSolution p u → lowerRoot p trough < u 0 →
      let w := fun t => (u t : EReal)
      (lowerRoot p trough : EReal) < liminf w atTop ∧
        liminf w atTop ≤ limsup w atTop ∧ limsup w atTop < (upperRoot p peak : EReal)
    (∀ r, R ≤ r → ∀ a : ℝ,
      p.mortality * a ^ 2 - r * a + p.mortality * p.halfSaturation = 0 ↔
        a = lowerRoot p r ∨ a = upperRoot p r) ∧
    (p.intensity = 0 →
      (p.meanRate < R → extinction) ∧
      (R < p.meanRate →
        0 < low ∧ low < high ∧
        (∀ a > 0, IsBeeSolution p (fun _ => a) ↔ a = low ∨ a = high) ∧
        ∀ u, IsBeeSolution p u →
          (u 0 < low → Tendsto u atTop (nhds 0)) ∧
          (low < u 0 → Tendsto u atTop (nhds high)))) ∧
    (0 < p.intensity → p.intensity < 1 →
      (peak ≤ R → extinction) ∧
      (R ≤ trough → persistence) ∧
      (p.meanRate < R →
        let εc := R / p.meanRate - 1
        0 < εc ∧ (p.intensity ≤ εc ↔ peak ≤ R) ∧ (p.intensity ≤ εc → extinction)) ∧
      (R < p.meanRate →
        (p.intensity ≤ 1 - R / p.meanRate ↔ R ≤ trough) ∧
        (p.intensity ≤ 1 - R / p.meanRate → persistence)) ∧
      (∀ u, IsBeeSolution p u → (∀ t ≥ 0, 0 < u t) →
        (∀ t ≥ 0, u (t + p.seasonLength) = u t) →
        let B := ∫ t in (0 : ℝ)..p.seasonLength,
          layingRate p t * recruitmentSlope p.halfSaturation (u t) - p.mortality
        (B < 0 → IsStableAtInitialPhase (IsBeeSolution p) u) ∧
        (0 < B → ¬ IsStableAtInitialPhase (IsBeeSolution p) u) ∧
        ∀ ω dm : ℝ,
          let z := fun t => (u t, (0 : ℝ))
          let M := ∫ t in (0 : ℝ)..p.seasonLength, miteGain ω (u t) - dm
          IsCoupledSolution p ω dm z ∧ (∀ t ≥ 0, z (t + p.seasonLength) = z t) ∧
            (B < 0 → M < 0 → IsStableAtInitialPhase (IsCoupledSolution p ω dm) z))) ∧
    (∀ u : ℝ, HasDerivAt (recruitment p.halfSaturation)
      (recruitmentSlope p.halfSaturation u) u)

end WantedExt.Biology.SeasonalHoneyBeeColonyWanted
