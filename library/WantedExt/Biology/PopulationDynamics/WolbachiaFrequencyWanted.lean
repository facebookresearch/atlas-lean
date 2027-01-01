/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.PlanarFlowStability

/-!
# Wolbachia infection-frequency threshold
-/

@[expose] public section

open Set Filter
open scoped Topology
open MathlibExt.Analysis.ODE.PlanarFlowStability

namespace PopulationDynamics.Wolbachia

/-- The ATLAS formulation of the threshold claim attributed to Hu et al. uses infected and
uninfected counts `x, y`, perfect maternal transmission, complete cytoplasmic incompatibility
and equal sex ratio. On the nonnegative quadrant with `x + y > 0` the equations are
`x' = (bI - δI)x - d x(x + y)` and `y' = bU y²/(x + y) - δU y - d y(x + y)`.
Take real rates `d > 0`, `0 ≤ δU ≤ δI`, `bI ≤ bU`, `bI > d + δI` and `bU > d + δU`.
Write `a = bI - δI + δU`, `c = bU - bI + δI - δU`, `κ = (bI - δI)/d` and `θ = 1 - a/bU`.

The target asks for a forward solution in this domain from each of its points and for the
following properties of the field and all such solutions:

* The frequency `p = x/(x + y)` satisfies `p' = p(1-p)(a-bU(1-p)) = bU p(1-p)(p-θ)` for
  nonnegative times, with a right derivative at zero.
* If `c > 0`, then `θ > 0`, `E₁ = (0, (bU - δU)/d)` and `E₂ = (κ, 0)` are Lyapunov stable
  relative to the domain, and `E₃ = (κc/bU, κa/bU)` is a hyperbolic saddle in it. The line
  `p = θ`, equivalently `y = (a/c)x`, is invariant. The basins of `E₁` and `E₂` consist
  respectively of the points above and below it. From `p(0) > θ` the frequency increases
  monotonically to one (allowing `p(0) = 1`); from `0 < p(0) < θ` it decreases monotonically
  to zero.
* If `bU = bI` and `δI = δU`, then `θ = 0`, `E₃ = E₁`, `p' = bU p²(1-p)` and `p` tends to
  one for `p(0) > 0`.

Source: [L. Hu, C. Yang, Y. Hui et al., *Mosquito control based on pesticides and endosymbiotic
bacterium Wolbachia* (Eqs. 1, 2, 5 and 6)][hu2021wolbachia] (not read; unverified). -/
theorem_wanted infection_frequency_threshold {bI bU δI δU d : ℝ}
    (hd : 0 < d) (hδU : 0 ≤ δU) (hδ : δU ≤ δI) (hb : bI ≤ bU)
    (hI : d + δI < bI) (hU : d + δU < bU) :
    let D : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 < q.1 + q.2}
    let F : ℝ × ℝ → ℝ × ℝ := fun (x, y) =>
      ((bI - δI) * x - d * x * (x + y), bU * (y / (x + y)) * y - δU * y - d * y * (x + y))
    let solution := fun z : ℝ → ℝ × ℝ =>
      IsIntegralCurveOn z (fun _ => F) (Ici 0) ∧ MapsTo z (Ici 0) D
    let freq := fun q : ℝ × ℝ => q.1 / (q.1 + q.2)
    let a := bI - δI + δU
    let c := bU - bI + δI - δU
    let κ := (bI - δI) / d
    let θ := 1 - a / bU
    let E₁ : ℝ × ℝ := (0, (bU - δU) / d)
    let E₂ : ℝ × ℝ := (κ, 0)
    let E₃ := (κ * c / bU, κ * a / bU)
    (∀ q ∈ D, ∃ z, z 0 = q ∧ solution z) ∧
      (0 < c → 0 < θ ∧ IsStable F D E₁ ∧ IsStable F D E₂ ∧ E₃ ∈ D ∧ IsSaddle F E₃ ∧
        ∀ q ∈ D, freq q = θ ↔ q.2 = a / c * q.1) ∧
      (bU = bI → δI = δU → θ = 0 ∧ E₃ = E₁) ∧
      ∀ z, solution z →
        let p := freq ∘ z
        (∀ t ∈ Ici (0 : ℝ),
          let r := p t * (1 - p t) * (a - bU * (1 - p t))
          HasDerivWithinAt p r (Ici 0) t ∧ r = bU * p t * (1 - p t) * (p t - θ)) ∧
        (0 < c →
          (θ < p 0 → MonotoneOn p (Ici 0) ∧ Tendsto p atTop (𝓝 1)) ∧
          (0 < p 0 → p 0 < θ → AntitoneOn p (Ici 0) ∧ Tendsto p atTop (𝓝 0)) ∧
          (p 0 = θ → ∀ t ∈ Ici (0 : ℝ), p t = θ) ∧
          (Tendsto z atTop (𝓝 E₁) ↔ a / c * (z 0).1 < (z 0).2) ∧
          (Tendsto z atTop (𝓝 E₂) ↔ (z 0).2 < a / c * (z 0).1)) ∧
        (bU = bI → δI = δU →
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (bU * p t ^ 2 * (1 - p t)) (Ici 0) t) ∧
          (0 < p 0 → Tendsto p atTop (𝓝 1)))

end PopulationDynamics.Wolbachia
