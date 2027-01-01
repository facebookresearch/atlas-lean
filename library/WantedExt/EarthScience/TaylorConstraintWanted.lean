/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Physlib.SpaceAndTime.Space.Derivatives.Curl

/-! # Taylor's constraint for magnetostrophic dynamos -/

namespace WantedExt.EarthScience.TaylorConstraint

open MeasureTheory
open scoped ContDiff Matrix RealInnerProductSpace

/-- **Taylor's constraint.** Backus, Parker and Constable attribute the following result to Taylor.
At any fixed time, let the velocity `u`, magnetic field `B`, reduced pressure `p` and buoyancy `Θ`
of a conducting Boussinesq fluid be smooth on the closed ball of radius `a` about the origin.
The reference density `ρ₀` and angular velocity `(0, 0, Ω)` are constant. Write `J = μ₀⁻¹ curl B`,
with `μ₀ ≠ 0` so the physical reciprocal is defined even though Lean totalises inversion.
Assume `div u = 0` in the open ball and zero normal velocity on the sphere. In the open ball
assume magnetostrophic balance: twice the density times the cross product of angular velocity
with `u` equals `-grad p + J × B + ρ₀ Θ g(r) r̂`, with `r` the distance to the centre and `r̂`
the outward radial unit vector (zero at the centre).

For every `0 < s < a`, the integral of the azimuthal component of `J × B` over the coaxial
cylinder of radius `s` inside the ball vanishes. Its lateral area element is `s dφ dz`, with
`0 ≤ φ < 2π`, `|z| < √(a² - s²)` and azimuthal unit vector `(-sin φ, cos φ, 0)`.

Source: Taylor, J. B. (1963). The magneto-hydrodynamics of a rotating fluid and the earth's
dynamo problem. *Proceedings of the Royal Society of London A* 274(1357), pp. 274-283,
[DOI:10.1098/rspa.1963.0130](https://doi.org/10.1098/rspa.1963.0130), credited for the constraint
as presented in Backus, Parker and Constable (1996), Ch. 6, §6.6.1, pp. 285-286, and Moffatt and
Dormy (2019), Ch. 13, §13.6.1, pp. 384-385 (not read; unverified).

Source: Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*, 1st
edition. Cambridge University Press, Ch. 6, §6.6.1 "The Taylor Theorem", pp. 285-286
(not read; unverified).

Source: Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition.
Cambridge University Press, Ch. 13, §13.6.1 "Necessary condition for a steady solution U(x)",
pp. 384-385, [DOI:10.1017/9781107588691](https://doi.org/10.1017/9781107588691)
(not read; unverified). -/
public theorem_wanted taylor_constraint
    (a ρ₀ Ω μ₀ : ℝ) (_hμ : μ₀ ≠ 0) (g : ℝ → ℝ)
    (u B : Space → EuclideanSpace ℝ (Fin 3)) (p Θ : Space → ℝ)
    (hu : ContDiffOn ℝ ∞ u (Metric.closedBall 0 a))
    (hB : ContDiffOn ℝ ∞ B (Metric.closedBall 0 a))
    (hp : ContDiffOn ℝ ∞ p (Metric.closedBall 0 a))
    (hΘ : ContDiffOn ℝ ∞ Θ (Metric.closedBall 0 a))
    (hdiv : ∀ x ∈ Metric.ball (0 : Space) a, Space.div u x = 0)
    (hwall : ∀ x ∈ Metric.sphere (0 : Space) a, ⟪u x, Space.chartEuclidean 3 x⟫ = 0) :
    let J := fun x => μ₀⁻¹ • Space.curl B x
    let F := fun x => J x ⨯ₑ₃ B x
    (∀ x ∈ Metric.ball (0 : Space) a,
      (2 * ρ₀) • (WithLp.toLp 2 ![0, 0, Ω] ⨯ₑ₃ u x) =
        -Space.grad p x + F x +
          (ρ₀ * Θ x * g ‖x‖) • NormedSpace.normalize (Space.chartEuclidean 3 x)) →
    ∀ s : ℝ, 0 < s → s < a →
      let h := Real.sqrt (a ^ 2 - s ^ 2)
      (∫ q in Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioo (-h) h,
        let x : Space := ⟨![s * Real.cos q.1, s * Real.sin q.1, q.2]⟩
        let eφ := WithLp.toLp 2 ![-Real.sin q.1, Real.cos q.1, 0]
        s * ⟪F x, eφ⟫) = 0

end WantedExt.EarthScience.TaylorConstraint
