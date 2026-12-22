/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Self-energy of a ball with constant volume charge density -/

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace WantedExt.Physics

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- For real charge `Q` and positive vacuum permittivity `ε₀`, take any radius `R > 0`.
The density is `c = 3 Q / (4 π R³)` on the closed ball about zero in three dimensions and zero
elsewhere. With `φ` its Coulomb potential and `E = -∇φ`, the energy `U = (1/2) ∫ ρ φ` equals
`(ε₀/2) ∫ ‖E‖²` over all space and is `(3/5) Q² / (4 π ε₀ R)`. The open interior and strict
exterior contribute `Q² / (40 π ε₀ R)` and `Q² / (8 π ε₀ R)` to the field energy, respectively.

At fixed density the charge up to radius `r` is `q(r) = Q r³ / R³`. For `0 < r ≤ R`, its rate
of increase is `4 π c r²` and the energy of the growing ball has derivative
`q(r) q'(r) / (4 π ε₀ r)`. Integrating this shell cost from zero to `R` gives `U`, equivalently
`4 π c² R⁵ / (15 ε₀)`. At fixed nonzero charge, `U` tends to positive infinity as the radius
approaches zero from above.

The source gives the assembly calculation and the general energy integrals. It does not prove
the field-energy split for the solid ball; its point-charge discussion uses a surface charge
rather than taking the limit of uniform volume charges.

Source: [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II
(§8-1, (8.4)–(8.7); §8-5, (8.27)–(8.28), (8.30), (8.35); §28-1, (28.1)–(28.2))][feynman2010II]. -/
public theorem_wanted uniformlyChargedBall_energy {Q ε₀ : ℝ} (hε : 0 < ε₀) :
    let density (a R : ℝ) (x : V) := if ‖x‖ ≤ R then 3 * a / (4 * π * R ^ 3) else 0
    let φ (a R : ℝ) (x : V) := 1 / (4 * π * ε₀) * ∫ y, density a R y / ‖x - y‖
    let U (a R : ℝ) := (1 / 2 : ℝ) * ∫ x, density a R x * φ a R x
    (∀ R : ℝ, 0 < R →
      let E := fun x : V ↦ -gradient (φ Q R) x
      let c := 3 * Q / (4 * π * R ^ 3)
      let q := fun r : ℝ ↦ Q * r ^ 3 / R ^ 3
      let cost := fun r : ℝ ↦ q r * (4 * π * c * r ^ 2) / (4 * π * ε₀ * r)
      U Q R = ε₀ / 2 * (∫ x, ‖E x‖ ^ 2) ∧
      U Q R = 3 / 5 * (Q ^ 2 / (4 * π * ε₀ * R)) ∧
      ε₀ / 2 * (∫ x in ball (0 : V) R, ‖E x‖ ^ 2) = Q ^ 2 / (40 * π * ε₀ * R) ∧
      ε₀ / 2 * (∫ x in (closedBall (0 : V) R)ᶜ, ‖E x‖ ^ 2) = Q ^ 2 / (8 * π * ε₀ * R) ∧
      (∀ r ∈ Ioc 0 R, HasDerivAt q (4 * π * c * r ^ 2) r ∧
        HasDerivAt (fun s ↦ U (q s) s) (cost r) r) ∧
      (∫ r in (0 : ℝ)..R, cost r) = U Q R ∧
      U Q R = 4 * π * c ^ 2 * R ^ 5 / (15 * ε₀)) ∧
    (Q ≠ 0 → Tendsto (U Q) (𝓝[>] 0) atTop)

end WantedExt.Physics
