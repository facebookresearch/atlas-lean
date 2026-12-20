/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Physiology.BloodFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace WantedExt.Biology.BloodFlowWanted

open scoped Real Topology

/-- **Moens–Korteweg pulse-wave velocity.** Let the pressure law `p` be strictly increasing
and `C¹` on positive areas, with `p'(A₀) > 0` at the uniform resting area `A₀ > 0`. For density
`ρ > 0`, the area compliance `Cₐ = 1 / p'(A₀)` and the Bramwell–Hill speed
`c₀ = √((A₀ / ρ) p'(A₀)) = √(A₀ / (ρ Cₐ))` are positive. Strict increase is part of the tube
law assumption; the linearization itself needs only the local behavior at `A₀`.

At any position and time where the perturbations `a, q` have both first partials, put
`A = A₀ + ε a` and `Q = ε q`. The derivative at `ε = 0` of the inviscid flat-profile residuals
`(A_t + Q_x, Q_t + (Q² / A)_x + (A / ρ) p(A)_x)` is `(a_t + q_x, q_t + c₀² a_x)`.
For small `ε`, `fluxX ε` is the spatial derivative of a local representative of the blood-flow
model's partial flux `Q² / A`. Only this flux is used: the unit values for damping, stiffness
and exponent needed to access it affect neither the flux nor the inviscid equations.

The spatial coefficient matrix of the linearized system has precisely the characteristic
speeds `±c₀`. Where `a, q` are jointly `C²` and the linearized residuals vanish in a
neighborhood, both `a_tt = c₀² a_xx` and `q_tt = c₀² q_xx` hold.

For positive equilibrium radius `r₀`, wall thickness `h` and circumferential Young's modulus
`E`, suppose `A₀ = π r₀²` and `p(π r²) - p₀ = (E h / r₀²) (r - r₀)` near `r₀` for some
reference pressure `p₀`. Then `p'(A₀) = E h / (2 π r₀³)` and `c₀ = √(E h / (2 ρ r₀))`.

Source: ATLAS, *Moens–Korteweg pulse-wave velocity*, theorem, parts 1 and 2 and proof sketch
(Biology, Physiology, Circulation, Windkessel models and arterial pulse waves). -/
public theorem_wanted moens_korteweg_pulse_wave_velocity
    (p : ℝ → ℝ) (A₀ ρ : ℝ) (hA₀ : 0 < A₀) (hρ : 0 < ρ)
    (hp : ContDiffOn ℝ 1 p (Set.Ioi 0)) (_hmono : StrictMonoOn p (Set.Ioi 0))
    (hp' : 0 < deriv p A₀) :
    let Cₐ := (deriv p A₀)⁻¹
    let c₀ := Real.sqrt (A₀ / ρ * deriv p A₀)
    let flux := (one_dimensional_blood_flow_model_with_viscous_damping ρ 1 1 A₀ 1 1
      hρ le_rfl one_pos hA₀ one_pos one_pos).1.momentumFlux
    let dx := fun (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) => deriv (fun x => f (x, z.2)) z.1
    let dt := fun (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) => deriv (fun t => f (z.1, t)) z.2
    let B := fun u v : ℝ => (v, c₀ ^ 2 * u)
    let linear := fun (a q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) =>
      (dt a z, dt q z) + B (dx a z) (dx q z)
    0 < Cₐ ∧ 0 < c₀ ∧ c₀ = Real.sqrt (A₀ / (ρ * Cₐ)) ∧
    (∀ (a q : ℝ × ℝ → ℝ) (z : ℝ × ℝ),
      DifferentiableAt ℝ (fun x => a (x, z.2)) z.1 →
      DifferentiableAt ℝ (fun t => a (z.1, t)) z.2 →
      DifferentiableAt ℝ (fun x => q (x, z.2)) z.1 →
      DifferentiableAt ℝ (fun t => q (z.1, t)) z.2 →
      let A := fun (ε : ℝ) w => A₀ + ε * a w
      let Q := fun (ε : ℝ) w => ε * q w
      ∃ fluxX : ℝ → ℝ,
        (∀ᶠ ε in 𝓝 0, ∃ f : ℝ → ℝ,
          (∀ᶠ x in 𝓝 z.1, flux (A ε (x, z.2)).toNNReal (Q ε (x, z.2)) = some (f x)) ∧
          HasDerivAt f (fluxX ε) z.1) ∧
        HasDerivAt (fun ε => (dt (A ε) z + dx (Q ε) z,
          dt (Q ε) z + fluxX ε + A ε z / ρ * dx (p ∘ A ε) z)) (linear a q z) 0) ∧
    (∀ s : ℝ, (∃ u v : ℝ, (u, v) ≠ (0, 0) ∧ B u v = (s * u, s * v)) ↔
      s = c₀ ∨ s = -c₀) ∧
    (∀ (a q : ℝ × ℝ → ℝ) (z : ℝ × ℝ), ContDiffAt ℝ 2 a z → ContDiffAt ℝ 2 q z →
      (∀ᶠ w in 𝓝 z, linear a q w = (0, 0)) →
      dt (dt a) z = c₀ ^ 2 * dx (dx a) z ∧ dt (dt q) z = c₀ ^ 2 * dx (dx q) z) ∧
    ∀ r₀ h E p₀ : ℝ, 0 < r₀ → 0 < h → 0 < E → A₀ = π * r₀ ^ 2 →
      (∀ᶠ r in 𝓝 r₀, p (π * r ^ 2) - p₀ = E * h / r₀ ^ 2 * (r - r₀)) →
      HasDerivAt p (E * h / (2 * π * r₀ ^ 3)) A₀ ∧ c₀ = Real.sqrt (E * h / (2 * ρ * r₀))

end WantedExt.Biology.BloodFlowWanted
