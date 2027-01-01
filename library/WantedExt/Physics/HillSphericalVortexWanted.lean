/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Physlib.SpaceAndTime.Space.Derivatives.Curl

/-! # Hill's spherical vortex -/

open Filter Topology
open scoped InnerProductSpace

namespace WantedExt.Physics

/-- **Hill's spherical vortex.** Fix a radius `a > 0`, a speed `U > 0`, a constant density
`ρ > 0` and a body-force potential `Φ` differentiable in space at each time. There is a steady,
continuous velocity `w` on all of three-space relative to the sphere centred at `(Ut, 0, 0)`.
In the laboratory frame `V(t,q) = w(q - (Ut, 0, 0)) + (U, 0, 0)` tends to zero at spatial
infinity for every time `t`, and there is a pressure `p` continuous in space at each time.
Off the sphere, `w` is differentiable and divergence-free, `V` has time and space derivatives,
and `p` is spatially differentiable. They satisfy the inviscid Euler momentum equation
`ρ(∂ₜV + (V · ∇)V) = -∇p - ρ∇Φ` there.

In the moving frame, `w` has axial component `u(x,s)` and radial component `v(x,s)` at cylindrical
radius `s ≥ 0`, independently of azimuth, with no swirl. Continuity of `w` gives the extension to
the axis and matching tangential velocities at `r = a`, where the normal velocity is zero.
For `r = √(x² + s²)` and `A = -3U/(2a²)`, take `ψ = A s²(a² - r²)/2` on `r ≤ a` and
`ψ = U s²(1 - a³/r³)/2` on `r > a`. For `s > 0`, `ψ_s = -s u` and `ψ_x = s v`, including on the
sphere. On the meridian `(x,s,0)` the curl points in the azimuthal direction with signed component
`∂ₓv - ∂ₛu = 15Us/(2a²)` for `r < a` and zero for `r > a`. At `s = 0` the derivatives use the
same Cartesian slice through the axis. No derivative of `w` across the sphere is required.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Dover, 1945, Ch. VII, Art. 146, opening and (1),
pp. 203–204; Art. 161, (1)–(2), p. 236; Art. 165, (13)–(16) and discussion following the
figure, pp. 245–246)][lamb1945hydrodynamics] (not read; unverified). -/
public theorem_wanted hill_spherical_vortex (a U ρ : ℝ) (ha : 0 < a) (hU : 0 < U) (hρ : 0 < ρ)
    (Φ : ℝ → Space 3 → ℝ) (hΦ : ∀ t, Differentiable ℝ (Φ t)) :
    let A := -(3 * U) / (2 * a ^ 2)
    let r (x s : ℝ) := Real.sqrt (x ^ 2 + s ^ 2)
    let ψ (x s : ℝ) :=
      if r x s ≤ a then A * s ^ 2 * (a ^ 2 - r x s ^ 2) / 2
      else U * s ^ 2 * (1 - a ^ 3 / r x s ^ 3) / 2
    let center (t : ℝ) : Space 3 := ⟨![U * t, 0, 0]⟩
    let meridian (x s : ℝ) : Space 3 := ⟨![x, s, 0]⟩
    ∃ (w : Space 3 → EuclideanSpace ℝ (Fin 3)) (p : ℝ → Space 3 → ℝ),
      let u (x s : ℝ) := w (meridian x s) 0
      let v (x s : ℝ) := w (meridian x s) 1
      let V (t : ℝ) (q : Space 3) := w (q - center t) + EuclideanSpace.single 0 U
      Continuous w ∧
      (∀ q, ‖q‖ ≠ a → DifferentiableAt ℝ w q ∧ Space.div w q = 0) ∧
      (∀ q, ‖q‖ = a → ⟪w q, Space.basis.repr q⟫_ℝ = 0) ∧
      (∀ x s b c : ℝ, 0 ≤ s → b ^ 2 + c ^ 2 = 1 →
        w ⟨![x, s * b, s * c]⟩ = WithLp.toLp 2 ![u x s, v x s * b, v x s * c]) ∧
      (∀ x s : ℝ, 0 < s →
        HasDerivAt (ψ x) (-s * u x s) s ∧ HasDerivAt (fun y => ψ y s) (s * v x s) x) ∧
      (∀ x s : ℝ, 0 ≤ s → r x s ≠ a →
        let ω := deriv (fun y => v y s) x - deriv (u x) s
        Space.curl w (meridian x s) = WithLp.toLp 2 ![0, 0, ω] ∧
        ω = if r x s < a then 15 * U * s / (2 * a ^ 2) else 0) ∧
      ∀ t : ℝ, Continuous (p t) ∧
        Tendsto (V t) (comap (fun q : Space 3 => ‖q‖) atTop) (𝓝 0) ∧
        ∀ q : Space 3, ‖q - center t‖ ≠ a →
          DifferentiableAt ℝ (p t) q ∧ DifferentiableAt ℝ (V t) q ∧
          DifferentiableAt ℝ (fun τ => V τ q) t ∧
          ρ • (deriv (fun τ => V τ q) t + fderiv ℝ (V t) q (Space.basis.repr.symm (V t q))) =
            -Space.grad (p t) q - ρ • Space.grad (Φ t) q

end WantedExt.Physics
