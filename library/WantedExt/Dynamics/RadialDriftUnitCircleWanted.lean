/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import MathlibExt.Analysis.ODE.RadialDrift
public import MathlibExt.Topology.ConwayKnotShared

/-!
# Radial drift near a periodic unit circle

The statement below is about the planar system `MathlibExt.Analysis.ODE.radialDriftField 2`: it
describes the orbit on the unit circle and how solutions behave inside and outside it. The
companion statement for `MathlibExt.Analysis.ODE.radialDriftField 1`, a unit circle that repels
on both sides, is proved in `MathlibExt.Analysis.ODE.RadialDriftRepelling`.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§8.4, Example 8.4.2,
  pp. 374–375, and Figure 8.11, p. 375)][lebl2026diffyqs]
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Dynamics.RadialDriftUnitCircle

open Filter Set Topology
open MathlibExt.Analysis.ODE (radialDriftField)
open MathlibExt.Analysis.ODE.PlanarFlowStability (IsPeriodicOrbit)
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (circle1)

/-- **A periodic unit circle that attracts only from the inside.** Consider the real planar
system
$$x' = y + (x^2 + y^2 - 1)^2 x, \qquad y' = -x + (x^2 + y^2 - 1)^2 y,$$
and write $r = \sqrt{x^2 + y^2}$ for the distance of a point $(x, y)$ to the origin. A solution
on an interval of times $t \ge 0$ containing $0$ is a curve whose velocity at each time of the
interval is the field, one-sided at the ends of the interval.

* The unit circle $x^2 + y^2 = 1$ is a periodic orbit, traced by $(\sin t, \cos t)$.
* The origin is stationary.
* From every initial point of radius $r_0$ with $0 < r_0 < 1$ there is a solution for all
  $t \ge 0$, and every such solution spirals outward toward the circle: it is
  $(r(t) \cos(\varphi_0 - t), r(t) \sin(\varphi_0 - t))$ for some angle $\varphi_0$, with $r$
  strictly increasing and $r(t) \to 1$ as $t \to \infty$, so that its distance $|r(t) - 1|$ to
  the circle tends to $0$.
* From every initial point of radius $r_0 > 1$, every solution on an interval $[0, T]$ spirals
  outward, in the same form with $r$ strictly increasing on $[0, T]$, and the radius is
  unbounded along the solutions from that point: for every $M$ there is a solution from that
  point on some interval $[0, T]$ whose radius exceeds $M$ at time $T$.

So the circle is a limit cycle, approached from inside only, and it is not asymptotically
stable.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§8.4,
Example 8.4.2, pp. 374–375, and Figure 8.11, p. 375)][lebl2026diffyqs], which describes these
behaviors in words. The source does not prove them, and it does not give the polar form with the
angle $\varphi_0 - t$. -/
theorem_wanted unitCircle_attracts_only_from_inside :
    let r : ℝ × ℝ → ℝ := fun p => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    IsPeriodicOrbit (radialDriftField 2) univ (fun t => (Real.sin t, Real.cos t)) ∧
    range (fun t => (Real.sin t, Real.cos t)) = circle1 ∧
    radialDriftField 2 0 = 0 ∧
    (∀ p₀ : ℝ × ℝ, 0 < r p₀ → r p₀ < 1 →
      (∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧ IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Ici 0)) ∧
      ∀ γ : ℝ → ℝ × ℝ, γ 0 = p₀ → IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Ici 0) →
        StrictMonoOn (fun t => r (γ t)) (Ici 0) ∧
        Tendsto (fun t => r (γ t)) atTop (𝓝 1) ∧
        ∃ φ₀ : ℝ, ∀ t ∈ Ici (0 : ℝ),
          γ t = (r (γ t) * Real.cos (φ₀ - t), r (γ t) * Real.sin (φ₀ - t))) ∧
    (∀ p₀ : ℝ × ℝ, 1 < r p₀ →
      (∀ (T : ℝ) (γ : ℝ → ℝ × ℝ), γ 0 = p₀ →
        IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Icc 0 T) →
          StrictMonoOn (fun t => r (γ t)) (Icc 0 T) ∧
          ∃ φ₀ : ℝ, ∀ t ∈ Icc 0 T,
            γ t = (r (γ t) * Real.cos (φ₀ - t), r (γ t) * Real.sin (φ₀ - t))) ∧
      ∀ M : ℝ, ∃ T : ℝ, 0 ≤ T ∧ ∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧
        IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Icc 0 T) ∧ M < r (γ T))

end WantedExt.Dynamics.RadialDriftUnitCircle
