/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common

/-! # Birkhoff's theorem

A spherically symmetric vacuum metric is written in coordinates `x = (x⁰, x¹, θ, φ)` as the warped
product `bhSphericalMetric h r`: `g = h_{ab} dxᵃ dxᵇ + r² (dθ² + sin²θ dφ²)` with a Lorentzian
metric `h` and area radius `r > 0` on an open set `V` of the orbit space `ℝ²`.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The Hawking mass `m = (r/2) (1 - h^{ab} ∂ₐr ∂ᵦr)` of a spherically symmetric metric with
orbit-space metric `h` and area radius `r`. -/
def bhHawkingMass (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (r : (Fin 2 → ℝ) → ℝ)
    (y : Fin 2 → ℝ) : ℝ :=
  r y / 2 * (1 - Matrix.toBilin' (h y)⁻¹ (bhGrad r y) (bhGrad r y))

/-- **Birkhoff's theorem (Jebsen 1921; Birkhoff 1923).** Let `V ⊆ ℝ²` be open, `h` a smooth
Lorentzian metric (`det h < 0`) and `r > 0` a smooth function on `V`, and suppose the
spherically symmetric metric `g = h_{ab} dxᵃ dxᵇ + r² (dθ² + sin²θ dφ²)` (`bhSphericalMetric`) is
Ricci-flat on `U = {x | (x⁰, x¹) ∈ V, θ ∈ (0, π)}`. Let `m = (r/2)(1 - h^{ab}∂ₐr ∂ᵦr)` be the
Hawking mass. Then:
* the critical set `{dr = 0}` of `r` has empty interior in `V`;
* `m` is constant on every connected open set where `dr ≠ 0`;
* every point with `dr ≠ 0` has a neighbourhood isometric to an open subset of the maximally
  extended Schwarzschild spacetime of mass `m`: there is a function `v` such that
  `Ψ = (v, r, θ, φ)` is injective there and pulls back the Eddington–Finkelstein form
  `kerrMetricIngoing m 0 = -(1 - 2m/r) dv² + 2 dv dr + r² dΩ²` to `g` (`v` may be an advanced or
  minus a retarded time, so both horizons and the white hole region are covered); `m < 0` gives
  the negative-mass Schwarzschild metric and `m = 0` Minkowski space;
* where `dr` is spacelike, there is `T` with `Ψ = (T, r, θ, φ)` pulling back the Schwarzschild
  form `kerrMetric m 0 = -(1 - 2m/r) dT² + (1 - 2m/r)⁻¹ dr² + r² dΩ²` to `g`, so the solution is
  static there;
* `k = (ε^{ab} ∂ᵦ r, 0, 0)`, with `ε^{01} = -ε^{10} = 1/√(-det h)` the area form of `h`, is a
  Killing field of `g` on `U` with `g(k, k) = -(1 - 2m/r)`.

Sources: J. T. Jebsen, Ark. Mat. Astron. Fys. 15 (1921), no. 18, English translation in Gen.
Relativ. Gravit. 37 (2005), 2253; G. D. Birkhoff, *Relativity and Modern Physics*, Harvard
University Press, 1923, p. 253; S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of
Space-Time*, Cambridge University Press, 1973, Appendix B. -/
public theorem_wanted birkhoff_theorem
    (V : Set (Fin 2 → ℝ)) (hV : IsOpen V)
    (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (r : (Fin 2 → ℝ) → ℝ)
    (hh : ∀ a b, ContDiffOn ℝ ∞ (fun y => h y a b) V) (hsymm : ∀ y ∈ V, (h y)ᵀ = h y)
    (hdet : ∀ y ∈ V, (h y).det < 0)
    (hr : ContDiffOn ℝ ∞ r V) (hrpos : ∀ y ∈ V, 0 < r y)
    (hvac : ∀ x : Fin 4 → ℝ, ![x 0, x 1] ∈ V → x 2 ∈ Ioo 0 π →
      ∀ i j, KaluzaKlein.ricci (bhSphericalMetric h r) x i j = 0) :
    let g := bhSphericalMetric h r
    let m := bhHawkingMass h r
    let U : Set (Fin 4 → ℝ) := {x | ![x 0, x 1] ∈ V ∧ x 2 ∈ Ioo 0 π}
    interior {y ∈ V | bhGrad r y = 0} = ∅ ∧
    (∀ W ⊆ V, IsOpen W → IsPreconnected W → (∀ y ∈ W, bhGrad r y ≠ 0) →
      ∃ m₀ : ℝ, ∀ y ∈ W, m y = m₀) ∧
    (∀ y₀ ∈ V, bhGrad r y₀ ≠ 0 → ∃ W ⊆ V, IsOpen W ∧ y₀ ∈ W ∧ ∃ v : (Fin 2 → ℝ) → ℝ,
      ContDiffOn ℝ ∞ v W ∧ InjOn (fun y => ![v y, r y]) W ∧
      ∀ x : Fin 4 → ℝ, ![x 0, x 1] ∈ W → x 2 ∈ Ioo 0 π →
        let Ψ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z => ![v ![z 0, z 1], r ![z 0, z 1], z 2, z 3]
        (bhJacobian Ψ x)ᵀ * kerrMetricIngoing (m y₀) 0 (Ψ x) * bhJacobian Ψ x = g x) ∧
    (∀ y₀ ∈ V, 0 < Matrix.toBilin' (h y₀)⁻¹ (bhGrad r y₀) (bhGrad r y₀) →
      ∃ W ⊆ V, IsOpen W ∧ y₀ ∈ W ∧ ∃ T : (Fin 2 → ℝ) → ℝ,
      ContDiffOn ℝ ∞ T W ∧ InjOn (fun y => ![T y, r y]) W ∧
      ∀ x : Fin 4 → ℝ, ![x 0, x 1] ∈ W → x 2 ∈ Ioo 0 π →
        let Ψ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z => ![T ![z 0, z 1], r ![z 0, z 1], z 2, z 3]
        (bhJacobian Ψ x)ᵀ * kerrMetric (m y₀) 0 (Ψ x) * bhJacobian Ψ x = g x) ∧
    (let k : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x =>
      let y : Fin 2 → ℝ := ![x 0, x 1]
      ![bhGrad r y 1 / √(-(h y).det), -(bhGrad r y 0) / √(-(h y).det), 0, 0]
     bhIsKillingFieldOn g k U ∧
      ∀ x ∈ U, Matrix.toBilin' (g x) (k x) (k x) = -(1 - 2 * m ![x 0, x 1] / r ![x 0, x 1]))

end WantedExt.Physics.BlackHoles
