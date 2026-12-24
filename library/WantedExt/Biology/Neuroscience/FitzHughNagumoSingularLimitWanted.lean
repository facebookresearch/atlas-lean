/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# FitzHugh–Nagumo travelling pulses: uniqueness of the singular wave speed, and canards

Wanted statements for the parts of Guckenheimer and Kuehn's singular-limit analysis that
`Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit` does not prove:

* the wave speed of a singular homoclinic orbit is the explicit `frontSpeed p`
  (`hasSingularHomoclinic_speed`). Together with `singularHomoclinic_ends` it says that the
  singular homoclinic curve for positive wave speed is the graph of `frontSpeed` over
  `(p*, p₋)`, ending at `(p₋, s*)` and `(p*, 0)` (Proposition 7);
* the maximal canard of the two-slow/one-fast reduction (17) near the fold point
  `(x₁,₋, c(x₁,₋))` lies at `p = p₋ + O(ε)` (`canard_location`, Proposition 3), and the
  canard cycles born there are stable (`canard_cycles_stable`, Proposition 4).

## Implementation notes

* A maximal canard is a trajectory in the intersection of the attracting and the repelling
  slow manifolds. `IsCanard` encodes it without slow manifolds: a solution of (17) that runs
  from the left branch through the fold to the middle branch while staying within a tolerance
  of the critical curve. With the tolerance `√ε`, larger than the `O(ε^{2/3})` distance of the
  slow manifolds from the critical curve near the fold, the maximal canard is such a
  trajectory, and following the repelling branch for a fixed reach pins `p` to within an
  exponentially small distance of the maximal canard point.
* In (17) the branch `x₁ < x₁,₋` of the critical curve attracts and the middle branch
  `x₁,₋ < x₁ < x₁,₊` repels.

## References

* J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
  singular limit*, Discrete Contin. Dyn. Syst. Ser. S 2 (2009), 851–872,
  <https://doi.org/10.3934/dcdss.2009.2.851>; preprint arXiv:1201.5901,
  <https://doi.org/10.48550/arXiv.1201.5901>, Sections 2.3 and 3.2.
* M. Krupa and P. Szmolyan, *Extending geometric singular perturbation theory to nonhyperbolic
  points — fold and canard points in two dimensions*, SIAM J. Math. Anal. 33 (2001), 286–314,
  Theorem 3.1, and *Relaxation oscillation and canard explosion*, J. Differential Equations
  174 (2001), 312–368, Theorem 3.4, as the source applies them.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Neuroscience.FitzHughNagumoSingularLimitWanted

open Filter Set Topology
open Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit
open MathlibExt.Analysis.ODE.PlanarFlowStability

/-- The wave speed of a singular homoclinic orbit is `frontSpeed p`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2, Proposition 7 and Fig. 9. The
source computes the curve numerically and does not prove that the speed is unique. -/
public theorem_wanted hasSingularHomoclinic_speed {p s : ℝ} (h : HasSingularHomoclinic p s) :
    s = frontSpeed p

/-- The two-slow/one-fast reduction (17) of the source, after rescaling time by `s`:
`ε ẋ₁ = f(x₁) - y + p`, `ẏ = x₁ - y`, for the state `(x₁, y)`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2.3, Proposition 2, Eq. (17). -/
def reducedField (ε p : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := ((f z.1 - z.2 + p) / ε, z.1 - z.2)

/-- A canard of (17) through the fold point `(x₁,₋, c(x₁,₋))`, of reach `δ` and tolerance `ρ`:
a solution on `[0, T]` that starts within `ρ` of the point of the critical curve with
`x₁ = x₁,₋ - δ`, ends within `ρ` of the point with `x₁ = x₁,₋ + δ`, and stays within `ρ` of
the critical curve over `[x₁,₋ - δ, x₁,₋ + δ]`.

Source: introduced here, for the maximal canards of J. Guckenheimer and C. Kuehn, *Homoclinic
orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009), arXiv:1201.5901,
Section 2.3. -/
def IsCanard (ε p δ ρ : ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧ IsIntegralCurveOn γ (fun _ => reducedField ε p) (Icc 0 T) ∧
    dist (γ 0) (xFoldMinus - δ, c p (xFoldMinus - δ)) ≤ ρ ∧
    dist (γ T) (xFoldMinus + δ, c p (xFoldMinus + δ)) ≤ ρ ∧
    ∀ t ∈ Icc 0 T, ∃ x ∈ Icc (xFoldMinus - δ) (xFoldMinus + δ), dist (γ t) (x, c p x) ≤ ρ

/-- **Proposition 3 of the source**, at the page's precision. Near the fold point
`(x₁,₋, c(x₁,₋))` of the reduction (17), the maximal canard lies on `p(ε) = p₋ + O(ε)`, with
`p₋ = x₁,₋ - f(x₁,₋) ≈ 0.0510636`: for every small reach `δ` there is `K` such that, for all
small `ε > 0`, canards of reach `δ` and tolerance `√ε` exist for some `p` within `K ε` of
`p₋`, and only for such `p`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2.3, Proposition 3, which gives
`p(ε) = p₋ + 5ε/8 + O(ε^{3/2})` from Krupa and Szmolyan's Theorem 3.1 applied to its Eq. (20);
the page states only the order `O(ε)`. The encoding of the maximal canard by canards of
tolerance `√ε` is introduced here. -/
public theorem_wanted canard_location :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ K > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ p, |p - pMinus| ≤ K * ε ∧ ∃ γ T, IsCanard ε p δ (√ε) γ T) ∧
      ∀ p, (∃ γ T, IsCanard ε p δ (√ε) γ T) → |p - pMinus| ≤ K * ε

/-- The orbit of `γ` is orbitally asymptotically stable for (17): every point near it starts a
forward solution, and forward solutions starting near it stay near it and approach it.

Source: introduced here, for the stable canard cycles of J. Guckenheimer and C. Kuehn,
*Homoclinic orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009),
arXiv:1201.5901, Section 2.3, Proposition 4. -/
def OrbitallyAsymptoticallyStable (ε p : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  (∃ r > 0, ∀ z, Metric.infDist z (range γ) < r →
      ∃ ζ, IsIntegralCurveOn ζ (fun _ => reducedField ε p) (Ici 0) ∧ ζ 0 = z) ∧
    (∀ η > 0, ∃ θ > 0, ∀ ζ, IsIntegralCurveOn ζ (fun _ => reducedField ε p) (Ici 0) →
      Metric.infDist (ζ 0) (range γ) < θ → ∀ t, 0 ≤ t → Metric.infDist (ζ t) (range γ) < η) ∧
    ∃ θ > 0, ∀ ζ, IsIntegralCurveOn ζ (fun _ => reducedField ε p) (Ici 0) →
      Metric.infDist (ζ 0) (range γ) < θ →
      Tendsto (fun t => Metric.infDist (ζ t) (range γ)) atTop (𝓝 0)

/-- **Proposition 4 of the source.** The canard cycles of (17) born near the maximal canard
point are stable: for parameters `p` within `K ε` of `p₋` and all small `ε > 0`, every periodic
orbit of (17) that stays left of the second fold, `x₁ ≤ x₁,₊ - δ` (the small cycles of the Hopf
bifurcation near the fold and the canard cycles without head), is orbitally asymptotically
stable.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2.3: Proposition 4, from Krupa and
Szmolyan's Theorem 3.4 applied to its Eq. (20), and the statement that the Hopf bifurcations of
(17) are supercritical. The source checks the sign of the integral `R(h)` that the criterion
needs from a numerical plot (its Fig. 4) and does not prove it. -/
public theorem_wanted canard_cycles_stable :
    ∀ δ > 0, ∀ K > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p, |p - pMinus| ≤ K * ε →
      ∀ γ, IsPeriodicOrbit (reducedField ε p) univ γ → (∀ t, (γ t).1 ≤ xFoldPlus - δ) →
        OrbitallyAsymptoticallyStable ε p γ

end WantedExt.Biology.Neuroscience.FitzHughNagumoSingularLimitWanted
