/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common

/-! # Smarr's mass formula for Kerr–Newman black holes

The horizon quantities are given in closed form and the theorem also identifies each of them
with the geometric quantity it denotes, computed from the Kerr–Newman metric
`bhKerrNewmanMetric M a Q` and potential `bhKerrNewmanPotential a Q` in Boyer–Lindquist
coordinates `(t, r, θ, φ)`.
-/

@[expose] public section

open Set Filter Topology Asymptotics Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The Kerr–Newman horizon radii `r± = M ± √(M² - a² - Q²)`; `bhKNRadius M a Q 1 = r₊` and
`bhKNRadius M a Q (-1) = r₋`. -/
def bhKNRadius (M a Q s : ℝ) : ℝ :=
  M + s * √(M ^ 2 - a ^ 2 - Q ^ 2)

/-- The Kerr–Newman horizon area `A = 4π (r₊² + a²)`. -/
def bhKNArea (M a Q : ℝ) : ℝ :=
  4 * π * (bhKNRadius M a Q 1 ^ 2 + a ^ 2)

/-- The Kerr–Newman horizon angular velocity `Ω_H = a / (r₊² + a²)`. -/
def bhKNAngularVelocity (M a Q : ℝ) : ℝ :=
  a / (bhKNRadius M a Q 1 ^ 2 + a ^ 2)

/-- The Kerr–Newman surface gravity `κ = (r₊ - r₋) / (2 (r₊² + a²))`. -/
def bhKNSurfaceGravity (M a Q : ℝ) : ℝ :=
  (bhKNRadius M a Q 1 - bhKNRadius M a Q (-1)) / (2 * (bhKNRadius M a Q 1 ^ 2 + a ^ 2))

/-- The Kerr–Newman horizon electrostatic potential `Φ_H = Q r₊ / (r₊² + a²)`. -/
def bhKNElectricPotential (M a Q : ℝ) : ℝ :=
  Q * bhKNRadius M a Q 1 / (bhKNRadius M a Q 1 ^ 2 + a ^ 2)

/-- The lapse `N = √(-(g_tt - g_tφ² / g_φφ))` at `x` of a metric `g` in circular coordinates
`(t, r, θ, φ)`, where `t` and `φ` have no cross terms with `r` and `θ`: `N² = -g(ν, ν)` for the
evolution vector `ν = ∂_t - (g_tφ / g_φφ) ∂_φ` normal to `{t = const}`. The unit normal, the
velocity of the zero angular momentum observers, is `ν / N`. -/
def bhLapse (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ :=
  √(-(g x 0 0 - g x 0 3 ^ 2 / g x 3 3))

/-- **Smarr's formula (Smarr 1973).** For every Kerr–Newman black hole with `M > 0` and
`a² + Q² ≤ M²`, angular momentum `J = aM`, outer horizon radius `r₊`, and horizon quantities
`A = 4π(r₊² + a²)`, `Ω_H = a/(r₊² + a²)`, `κ = (r₊ - r₋)/(2(r₊² + a²))`, `Φ_H = Q r₊/(r₊² + a²)`:
`M = 2 Ω_H J + κ A / (4π) + Φ_H Q`. These are the geometric quantities of the metric `g` and
potential `A` of Kerr–Newman:
* `M` and `J` are read off at infinity: `g_tt = -1 + 2M/r + O(r⁻²)` and
  `g_tφ = -2J sin²θ / r + O(r⁻²)`;
* `A = ∫₀^π ∫₀^{2π} √(g_θθ g_φφ) dφ dθ` on the horizon `r = r₊`;
* `Ω_H` is the limit at the horizon of the frame-dragging angular velocity `-g_tφ / g_φφ`;
* `κ` is the limit at the horizon of `√(g^{rr}) ∂_r N` for the lapse
  `N = √(-(g_tt - g_tφ²/g_φφ))`, with `g^{rr} = Δ/Σ`;
* `Φ_H = -(A_t + Ω_H A_φ)` on the horizon, the electrostatic potential of the co-rotating
  horizon generator `ξ = ∂_t + Ω_H ∂_φ`.
The general stationary vacuum version `M = 2 Ω_H J + κA/(4π)` for Komar quantities
(Bardeen–Carter–Hawking) is not part of this module.

Sources: L. Smarr, Mass formula for Kerr black holes, Phys. Rev. Lett. 30 (1973), 71–73;
J. M. Bardeen, B. Carter and S. W. Hawking, The four laws of black hole mechanics, Comm. Math.
Phys. 31 (1973), 161–170. -/
public theorem_wanted smarr_mass_formula (M a Q : ℝ) (hM : 0 < M)
    (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    let g := bhKerrNewmanMetric M a Q
    let rp := bhKNRadius M a Q 1
    let J := a * M
    let A := bhKNArea M a Q
    let ΩH := bhKNAngularVelocity M a Q
    let κ := bhKNSurfaceGravity M a Q
    let ΦH := bhKNElectricPotential M a Q
    M = 2 * ΩH * J + κ * A / (4 * π) + ΦH * Q ∧
    (∀ t θ φ : ℝ,
      (fun r : ℝ => g ![t, r, θ, φ] 0 0 - (-1 + 2 * M / r)) =O[atTop] (fun r : ℝ => (r ^ 2)⁻¹) ∧
      (fun r : ℝ => g ![t, r, θ, φ] 0 3 - (-(2 * J * sin θ ^ 2 / r))) =O[atTop]
        (fun r : ℝ => (r ^ 2)⁻¹)) ∧
    A = ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      √(g ![0, rp, θ, φ] 2 2 * g ![0, rp, θ, φ] 3 3) ∧
    (∀ t θ φ : ℝ, θ ∈ Ioo 0 π →
      Tendsto (fun r : ℝ => -(g ![t, r, θ, φ] 0 3 / g ![t, r, θ, φ] 3 3)) (𝓝[>] rp) (𝓝 ΩH) ∧
      Tendsto (fun r : ℝ => √(bhKerrNewmanDelta M a Q r / kerrSigma a r θ) *
          deriv (fun s : ℝ => bhLapse g ![t, s, θ, φ]) r) (𝓝[>] rp) (𝓝 κ) ∧
      ΦH = -(bhKerrNewmanPotential a Q ![t, rp, θ, φ] 0 +
        ΩH * bhKerrNewmanPotential a Q ![t, rp, θ, φ] 3))

end WantedExt.Physics.BlackHoles
