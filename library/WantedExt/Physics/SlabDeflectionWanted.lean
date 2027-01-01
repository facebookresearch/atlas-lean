/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Physics.SlabDeflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Charge deflection from a spatial slab and a transverse magnetic field

The target relates the slab trajectory, outgoing direction, screen reading and magnetic
orbit to the charge and incident speed. Unlike `MathlibExt.Physics.electric_magnetic_deflection`,
it specifies the slab by position rather than assuming an exit event and a time schedule
for the force. The magnetic orbit is the forward image, with no choice of initial axes.
-/

open Set Matrix Real

namespace ChargeDeflection

/-- **Velocity and charge-to-mass ratio from electric and magnetic deflection.**
Let `q ≠ 0`, `m > 0` and `v > 0` be the charge, mass and incident speed in two Newtonian
experiments. Components `x₁, x₂, x₃` have indices `0, 1, 2`. Positions `x, y` have velocities
`u, w`, respectively, on `t ≥ 0`, with right derivatives at zero. In the first run `x` starts
at the origin with velocity `v e₁`. Its momentum change is the impulse of a force equal to
`q E e₂` inside `0 ≤ x₁ ≤ ℓ` and zero outside, for `ℓ > 0` and signed field `E`. In the second,
`y` starts anywhere at speed `v` perpendicular to a constant field `b` of strength `B > 0`,
under the magnetic force `q (w × b)` alone.

* The first coordinate advances at constant speed `v`. The slab portion lasts through
  `τ = ℓ/v` and lies in `x₃ = 0` on `x₂ = q E x₁²/(2 m v²)`, with vertex at entry for
  `E ≠ 0` and with no deflection for `E = 0`.
* At exit the signed angle `θ` from the first axis lies strictly between `-π/2` and `π/2`,
  with `tan θ = q E ℓ/(m v²)`. Motion thereafter is uniform along a line containing
  `(ℓ/2, 0, 0)`; for `E = 0` the entire line is the first axis.
* For `h ≥ 0` the screen `x₁ = ℓ + h` is reached at `(ℓ + h)/v`, with `x₃ = 0` and
  `δ = x₂ = q E ℓ (ℓ/2 + h)/(m v²)`.
* The second trajectory traces a full circle normal to `b` of radius `ρ = m v/(|q| B)`.
* For `E ≠ 0`, the displacement is nonzero, `v = |E| ℓ (ℓ/2 + h)/(|δ| B ρ)`,
  `|q|/m = v/(B ρ) = |E| ℓ (ℓ/2 + h)/(|δ| (B ρ)²)` and the signs of `q` and `δ/E` agree.

Source: The ATLAS page credits the parabola, midpoint and speed formula to
[H. Becquerel, *Déviation du rayonnement du radium dans un champ électrique*
(Comptes rendus 130, 1900, pp. 811–812) (not read; unverified)][becquerel1900deflection]. -/
public theorem_wanted spatial_slab_deflection {q m v ℓ h E B : ℝ}
    (hq : q ≠ 0) (hm : 0 < m) (hv : 0 < v) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hB : 0 < B)
    (x u y w : ℝ → Fin 3 → ℝ) (b : Fin 3 → ℝ)
    (he : IsElectricSlabMotion q m v ℓ E x u) (hb : IsTransverseMagneticMotion q m v B b y w) :
    let τ := ℓ / v
    let θ := arctan (u τ 1 / u τ 0)
    let T := (ℓ + h) / v
    let δ := x T 1
    let ρ := m * v / (|q| * B)
    (∀ t ∈ Ici 0, x t 0 = v * t ∧ u t 0 = v ∧ (x t 0 ∈ Icc 0 ℓ ↔ t ≤ τ) ∧
      (t ≤ τ → x t 1 = q * E / (2 * m * v ^ 2) * (x t 0) ^ 2 ∧ x t 2 = 0 ∧
        (E ≠ 0 → (x t 1 = 0 ↔ t = 0)))) ∧
    (0 < τ ∧ x τ 0 = ℓ ∧ θ ∈ Ioo (-(π / 2)) (π / 2) ∧
      tan θ = q * E * ℓ / (m * v ^ 2) ∧ u τ = ![v, v * tan θ, 0] ∧
      ∀ t ∈ Ici τ, u t = u τ ∧ x t = ![ℓ / 2, 0, 0] + (t - τ / 2) • u τ) ∧
    (τ ≤ T ∧ x T 0 = ℓ + h ∧ x T 2 = 0 ∧ δ = q * E * ℓ / (m * v ^ 2) * (ℓ / 2 + h)) ∧
    (0 < ρ ∧ ∃ c : Fin 3 → ℝ, y '' Ici 0 =
      {p | (p - c) ⬝ᵥ b = 0 ∧ √((p - c) ⬝ᵥ (p - c)) = ρ}) ∧
    (E ≠ 0 → δ ≠ 0 ∧ v = |E| * ℓ * (ℓ / 2 + h) / (|δ| * B * ρ) ∧
      |q| / m = v / (B * ρ) ∧ |q| / m = |E| * ℓ * (ℓ / 2 + h) / (|δ| * (B * ρ) ^ 2) ∧
      SignType.sign q = SignType.sign (δ / E))

end ChargeDeflection
