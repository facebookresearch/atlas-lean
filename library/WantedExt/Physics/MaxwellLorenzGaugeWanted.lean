/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Time.Derivatives

/-! # Maxwell's equations in the Lorenz gauge -/

namespace WantedExt.Physics

/-- For positive `c` and `ε₀`, jointly `C²` scalar and vector potentials define
`E = -∇φ - ∂ₜA` and `B = ∇ × A`. These fields satisfy both homogeneous Maxwell equations
without a gauge assumption. Under the everywhere Lorenz condition
`div A + c⁻² ∂ₜφ = 0`, Gauss's law and the Ampère–Maxwell law are respectively equivalent,
at every point, to the scalar and vector inhomogeneous wave equations for the potentials.
The charge density `ρ` and current density `j` are arbitrary functions.

Every jointly `C³` scalar function `ψ` gives transformed potentials
`φ' = φ - ∂ₜψ` and `A' = A + ∇ψ` with the same electric and magnetic fields.
Starting with potentials in the Lorenz gauge, the transformed potentials are in that gauge
everywhere if and only if `Δψ - c⁻² ∂ₜ²ψ = 0` everywhere.

Here `Time` is identified with `ℝ` by `Time.toRealCLE`, and `Space 3` with `ℝ³` by its
Euclidean coordinates. The `ContDiff` hypotheses are on the product `Time × Space 3`,
so regularity is joint in time and space; spatial vectors lie in `EuclideanSpace ℝ (Fin 3)`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Section 18-6, Eqs. (18.16)–(18.26),
[free online edition](https://www.feynmanlectures.caltech.edu/II_18.html). Section 18-6 gives the
gauge transformation (18.20) and the Lorenz condition (18.23); it does not state the residual-gauge
equivalence, which follows by substituting the former into the latter. -/
public theorem_wanted maxwell_lorenzGauge_waveEquations
    (c ε₀ : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀)
    (φ : Time → Space 3 → ℝ)
    (A : Time → Space 3 → EuclideanSpace ℝ (Fin 3))
    (hφ : ContDiff ℝ 2 (fun p : Time × Space 3 => φ p.1 p.2))
    (hA : ContDiff ℝ 2 (fun p : Time × Space 3 => A p.1 p.2))
    (ρ : Time → Space 3 → ℝ)
    (j : Time → Space 3 → EuclideanSpace ℝ (Fin 3)) :
    let E : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x =>
      -Space.grad (φ t) x - Time.deriv (fun s => A s x) t
    let B : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x => Space.curl (A t) x
    let Lorenz : (Time → Space 3 → ℝ) →
        (Time → Space 3 → EuclideanSpace ℝ (Fin 3)) → Prop := fun f V =>
      ∀ t x, Space.div (V t) x + (c ^ 2)⁻¹ * Time.deriv (fun s => f s x) t = 0
    (∀ t x, Space.div (B t) x = 0) ∧
    (∀ t x, Space.curl (E t) x = -Time.deriv (fun s => B s x) t) ∧
    (Lorenz φ A → ∀ t x,
      (Space.div (E t) x = ρ t x / ε₀ ↔
        Space.laplacian (φ t) x - (c ^ 2)⁻¹ *
          Time.deriv (Time.deriv (fun s => φ s x)) t = -(ρ t x / ε₀)) ∧
      ((c ^ 2) • Space.curl (B t) x - Time.deriv (fun s => E s x) t =
          ε₀⁻¹ • j t x ↔
        Space.laplacianVec (A t) x - (c ^ 2)⁻¹ •
          Time.deriv (Time.deriv (fun s => A s x)) t =
            -(ε₀ * c ^ 2)⁻¹ • j t x)) ∧
    ∀ (ψ : Time → Space 3 → ℝ),
      ContDiff ℝ 3 (fun p : Time × Space 3 => ψ p.1 p.2) →
      let φ' : Time → Space 3 → ℝ := fun t x => φ t x - Time.deriv (fun s => ψ s x) t
      let A' : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x =>
        A t x + Space.grad (ψ t) x
      (∀ t x, -Space.grad (φ' t) x - Time.deriv (fun s => A' s x) t = E t x) ∧
      (∀ t x, Space.curl (A' t) x = B t x) ∧
      (Lorenz φ A → (Lorenz φ' A' ↔
        ∀ t x, Space.laplacian (ψ t) x - (c ^ 2)⁻¹ *
          Time.deriv (Time.deriv (fun s => ψ s x)) t = 0))

end WantedExt.Physics
