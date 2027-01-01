/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common

/-! # Christodoulou's shock formation for three-dimensional relativistic fluids

Minkowski space `(ℝ⁴, η)` with coordinates `X = (t, x)`. Isentropic irrotational flow has a
potential `ϕ` with `h u_μ = ∂_μ ϕ`, where `h = √σ`, `σ = -η^{μν} ∂_μϕ ∂_νϕ` is the squared
enthalpy per particle, and the Euler equations reduce to `∂_μ (G(σ) ∂^μ ϕ) = 0` with
`G = n/h` given by the equation of state. Its characteristic hypersurfaces are null for the
acoustical metric `η + (1 - c_s²) u ⊗ u`, where `1/c_s² = 1 + 2σ G'(σ)/G(σ)`.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open WantedExt.Physics.BlackHoles
open scoped ContDiff
open KaluzaKlein (pd)

noncomputable section

namespace WantedExt.Physics.RelativisticMatter

/-- The irrotational relativistic Euler operator `∂_μ (G(σ) η^{μν} ∂_ν ϕ)` with
`σ = -η^{μν} ∂_μϕ ∂_νϕ`, for an equation of state `G = n/h` as a function of `σ = h²`. -/
def rmIrrotationalEulerOp (G : ℝ → ℝ) (ϕ : (Fin 4 → ℝ) → ℝ) (X : Fin 4 → ℝ) : ℝ :=
  ∑ μ, pd μ (fun Y => G (-Matrix.toBilin' bhMinkowski⁻¹ (bhGrad ϕ Y) (bhGrad ϕ Y)) *
    ∑ ν, bhMinkowski⁻¹ μ ν * pd ν ϕ Y) X

/-- The principal symbol `G(σ) η^{μν} ξ_μ ξ_ν - 2 G'(σ) (η^{μν} ∂_μϕ ξ_ν)²` of the linearized
irrotational Euler operator at the gradient `dϕ = P` and covector `ξ`, with `σ = -η(P, P)`. -/
def rmEulerPrincipalSymbol (G : ℝ → ℝ) (P ξ : Fin 4 → ℝ) : ℝ :=
  let σ := -Matrix.toBilin' bhMinkowski⁻¹ P P
  G σ * Matrix.toBilin' bhMinkowski⁻¹ ξ ξ - 2 * deriv G σ * Matrix.toBilin' bhMinkowski⁻¹ P ξ ^ 2

/-- **Christodoulou's shock formation theorem (2007).** Let `G` be a smooth equation of state
with `G > 0` near the constant state `ϕ₀ = -h₀ t` (fluid at rest, `σ₀ = h₀²`), with sound speed
`0 < c_s < 1` there (`1/c_s² = 1 + 2σ₀ G'(σ₀)/G(σ₀) > 1`), and not exceptional: the genuine
nonlinearity coefficient `d/ds` of the principal symbol along an acoustically null covector
`ξ`, `∂_s (symbol at dϕ₀ + sξ)(ξ)|_{s=0}`, is non-zero. Let `(ψ₀, ψ₁)` be a non-trivial smooth
perturbation supported in the unit ball, giving irrotational isentropic data
`ϕ = εψ₀`, `∂_tϕ = -h₀ + εψ₁` at `t = 0`, equal to the constant state outside the unit ball.
Then for one of the two signs `s = ±1` there is `ε₀ > 0` such that for every `ε ∈ (0, ε₀)` the
maximal classical development of the data `s ε (ψ₀, ψ₁)` ends in a shock: there is a time `T < ∞`
and a smooth solution of `∂_μ(G(σ) ∂^μ ϕ) = 0` on `[0, T) × ℝ³` that remains a non-degenerate fluid
state, whose fluid variables `∂ϕ` stay bounded and continuous, while its first derivatives `∂²ϕ` are
bounded on `[0, T']` for every `T' < T` and blow up as `t → T`. Christodoulou's monograph describes
the singular boundary, where the inverse density `μ` of the outgoing acoustical null hypersurfaces
vanishes, and gives an explicit non-degeneracy condition on the data.

Source: D. Christodoulou, *The Formation of Shocks in 3-Dimensional Fluids*, EMS Monographs in
Mathematics, European Mathematical Society, Zürich, 2007. -/
public theorem_wanted christodoulou_relativistic_euler_shock_formation (G : ℝ → ℝ) (h₀ : ℝ)
    (hh₀ : 0 < h₀) (hG : ContDiffOn ℝ ∞ G (Ioo (h₀ ^ 2 / 2) (2 * h₀ ^ 2)))
    (hGpos : ∀ σ ∈ Ioo (h₀ ^ 2 / 2) (2 * h₀ ^ 2), 0 < G σ)
    (hcs : 0 < 2 * h₀ ^ 2 * deriv G (h₀ ^ 2) / G (h₀ ^ 2))
    (hnl : ∃ ξ : Fin 4 → ℝ, ξ ≠ 0 ∧ rmEulerPrincipalSymbol G (Pi.single 0 (-h₀)) ξ = 0 ∧
      deriv (fun s : ℝ => rmEulerPrincipalSymbol G (Pi.single 0 (-h₀) + s • ξ) ξ) 0 ≠ 0)
    (ψ₀ ψ₁ : (Fin 3 → ℝ) → ℝ) (hψ₀ : ContDiff ℝ ∞ ψ₀) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hsupp : ∀ x, 1 ≤ bhEuclidRadius x → ψ₀ x = 0 ∧ ψ₁ x = 0)
    (hnontriv : ∃ x, ψ₀ x ≠ 0 ∨ ψ₁ x ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ (T : ℝ) (ϕ : (Fin 4 → ℝ) → ℝ),
      0 < T ∧ ContDiffOn ℝ ∞ ϕ {X | 0 ≤ X 0 ∧ X 0 < T} ∧
      (∀ X, 0 ≤ X 0 → X 0 < T → rmIrrotationalEulerOp G ϕ X = 0) ∧
      (∀ x, ϕ (bhSpacetimePoint 0 x) = s * ε * ψ₀ x ∧
        pd 0 ϕ (bhSpacetimePoint 0 x) = -h₀ + s * ε * ψ₁ x) ∧
      (∀ X, 0 ≤ X 0 → X 0 < T →
        -Matrix.toBilin' bhMinkowski⁻¹ (bhGrad ϕ X) (bhGrad ϕ X) ∈ Ioo (h₀ ^ 2 / 2) (2 * h₀ ^ 2) ∧
        pd 0 ϕ X < 0) ∧
      (∃ B, ∀ X, 0 ≤ X 0 → X 0 < T → ‖bhGrad ϕ X‖ ≤ B) ∧
      (∀ μ, ∃ L, Tendsto (fun t => (fun x => pd μ ϕ (bhSpacetimePoint t x)))
        (𝓝[<] T) (𝓝 L) ∧ Continuous L) ∧
      (∀ T' < T, ∃ B, ∀ X, 0 ≤ X 0 → X 0 ≤ T' → ∀ μ ν, |pd μ (fun Y => pd ν ϕ Y) X| ≤ B) ∧
      ¬ ∃ B, ∀ X, 0 ≤ X 0 → X 0 < T → ∀ μ ν,
        |pd μ (fun Y => pd ν ϕ Y) X| ≤ B

end WantedExt.Physics.RelativisticMatter
