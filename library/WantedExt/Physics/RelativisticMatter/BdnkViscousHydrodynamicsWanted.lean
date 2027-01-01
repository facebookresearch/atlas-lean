/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common

/-! # Bemfica–Disconzi–Noronha causal first-order relativistic viscous hydrodynamics

Minkowski space `(ℝ⁴, η)`, coordinates `X = (t, x)`. The unknown is `w = (ε, u¹, u², u³)`: the
energy density and the spatial components of the four-velocity, with `u⁰ = √(1 + |u|²)` so that
`η(u, u) = -1`. The Bemfica–Disconzi–Noronha–Kovtun stress tensor is a function of `w` and of
its first derivatives `Dw` (`Dw a μ = ∂_μ wₐ`), and the equations of motion are
`∂_μ T^{μν} = 0`, a second-order system for `w`.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open WantedExt.Physics.BlackHoles
open scoped ContDiff
open KaluzaKlein (pd)

noncomputable section

namespace WantedExt.Physics.RelativisticMatter

/-- Transport data of a BDNK fluid: pressure `P(ε)`, shear and bulk viscosities `η(ε)`, `ζ(ε)`,
and the first-order coefficients `τ_ε, τ_P, τ_Q, β_ε` as functions of `ε`. -/
structure rmBdnkCoefficients where
  /-- The equation of state `P(ε)`. -/
  P : ℝ → ℝ
  /-- The shear viscosity `η(ε)`. -/
  eta : ℝ → ℝ
  /-- The bulk viscosity `ζ(ε)`. -/
  zeta : ℝ → ℝ
  /-- The coefficient `τ_ε(ε)`. -/
  tauE : ℝ → ℝ
  /-- The coefficient `τ_P(ε)`. -/
  tauP : ℝ → ℝ
  /-- The coefficient `τ_Q(ε)`. -/
  tauQ : ℝ → ℝ
  /-- The coefficient `β_ε(ε)`. -/
  betaE : ℝ → ℝ

/-- The four-velocity `u = (√(1 + |u|²), u¹, u², u³)` of the state `w = (ε, u¹, u², u³)`. -/
def rmFourVelocity (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![√(1 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2), w 1, w 2, w 3]

/-- The derivatives `∂_μ u^ν` of the four-velocity from `w` and `Dw`:
`∂_μ u⁰ = (∑ᵢ uⁱ ∂_μ uⁱ)/u⁰`, `∂_μ uⁱ = Dw i μ`; returned as the matrix `(μ, ν) ↦ ∂_μ u^ν`. -/
def rmVelocityGradient (w : Fin 4 → ℝ) (Dw : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => if ν = 0 then
      (w 1 * Dw 1 μ + w 2 * Dw 2 μ + w 3 * Dw 3 μ) / rmFourVelocity w 0
    else Dw ν μ

/-- The BDNK stress tensor
`T^{μν} = (ε + 𝒜) u^μ u^ν + (P + Π) Δ^{μν} - 2η σ^{μν} + u^μ 𝒬^ν + u^ν 𝒬^μ`, with
`Δ^{μν} = η^{μν} + u^μ u^ν`, `𝒜 = τ_ε (u·∂ε + (ε + P) ∂·u)`,
`Π = -ζ ∂·u + τ_P (u·∂ε + (ε + P) ∂·u)`, `𝒬^ν = τ_Q (ε + P) u·∂u^ν + β_ε Δ^{νλ} ∂_λ ε`, and
`σ^{μν} = ½ Δ^{μα} Δ^{νβ} (∂_α u_β + ∂_β u_α - ⅔ Δ_{αβ} ∂·u)`, at the state `w` with gradient
`Dw`. -/
def rmBdnkTensor (c : rmBdnkCoefficients) (w : Fin 4 → ℝ) (Dw : Matrix (Fin 4) (Fin 4) ℝ)
    (μ ν : Fin 4) : ℝ :=
  let ε := w 0
  let u := rmFourVelocity w
  let du := rmVelocityGradient w Dw
  let ηi := bhMinkowski
  let Δu : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => ηi a b + u a * u b
  let Δl : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => ηi a b + (ηi *ᵥ u) a * (ηi *ᵥ u) b
  let divu := ∑ a, du a a
  let udε := ∑ a, u a * Dw 0 a
  let A := c.tauE ε * (udε + (ε + c.P ε) * divu)
  let Pb := -c.zeta ε * divu + c.tauP ε * (udε + (ε + c.P ε) * divu)
  let Q : Fin 4 → ℝ := fun b => c.tauQ ε * (ε + c.P ε) * ∑ a, u a * du a b +
    c.betaE ε * ∑ l, Δu b l * Dw 0 l
  let dul : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => ∑ g, ηi b g * du a g
  let σ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun m n => (1 / 2) * ∑ a, ∑ b,
    Δu m a * Δu n b * (dul a b + dul b a - (2 / 3) * Δl a b * divu)
  (ε + A) * u μ * u ν + (c.P ε + Pb) * Δu μ ν - 2 * c.eta ε * σ μ ν + u μ * Q ν + u ν * Q μ

/-- The BDNK equations of motion `∂_μ T^{μν}(w, Dw) = 0` evaluated on a field `w : ℝ⁴ → ℝ⁴`. -/
def rmBdnkResidual (c : rmBdnkCoefficients) (w : (Fin 4 → ℝ) → Fin 4 → ℝ) (X : Fin 4 → ℝ)
    (ν : Fin 4) : ℝ :=
  ∑ μ, pd μ (fun Y => rmBdnkTensor c (w Y) (bhJacobian w Y) μ ν) X

/-- The principal symbol `P(ξ)_{νa} = ξ_μ ξ_λ ∂T^{μν}/∂(∂_λ wₐ)` of the BDNK system at the state
`w` (with gradient `Dw`) and covector `ξ`. -/
def rmBdnkSymbol (c : rmBdnkCoefficients) (w : Fin 4 → ℝ) (Dw : Matrix (Fin 4) (Fin 4) ℝ)
    (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun ν a => ∑ μ, ∑ l, ξ μ * ξ l *
    fderiv ℝ (fun D => rmBdnkTensor c w D μ ν) Dw
      (Matrix.of fun b κ => if b = a ∧ κ = l then 1 else 0)

/-- The Bemfica–Disconzi–Noronha conditions on the transport coefficients, in invariant form on
the states with `ε ∈ I`: `ε + P > 0`, `0 < c_s² = P'(ε) < 1`, `η, ζ ≥ 0`; the symbol is causal
(every covector `ξ` with `det P(ξ) = 0` is non-timelike, `η⁻¹(ξ, ξ) ≥ 0`, so no characteristic
hypersurface is spacelike); and the system is uniformly strongly hyperbolic: `P(e⁰)` is
invertible and, for every unit spatial `ζ`, the companion matrix of
`s ↦ P(s e⁰ + ζ) = A s² + B s + C` is diagonalized by some `S` with
`‖S‖ ‖S⁻¹‖ ≤ K`. The explicit algebraic inequalities of BDN (2019) on `τ_ε, τ_P, τ_Q, β_ε, η, ζ`
are sufficient conditions for these properties. -/
def rmBdnkCausalHyperbolic (c : rmBdnkCoefficients) (I : Set ℝ) : Prop :=
  (∀ ε ∈ I, 0 < ε + c.P ε ∧ 0 < deriv c.P ε ∧ deriv c.P ε < 1 ∧ 0 ≤ c.eta ε ∧ 0 ≤ c.zeta ε) ∧
  (∀ w : Fin 4 → ℝ, w 0 ∈ I → ∀ Dw ξ, (rmBdnkSymbol c w Dw ξ).det = 0 →
    0 ≤ Matrix.toBilin' bhMinkowski ξ ξ) ∧
  (∀ Kc : Set (Fin 4 → ℝ), IsCompact Kc → (∀ w ∈ Kc, w 0 ∈ I) →
    ∃ K : ℝ, ∀ w ∈ Kc, ∀ Dw (ζ : Fin 3 → ℝ), bhEuclidRadius ζ = 1 →
      let P : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s => rmBdnkSymbol c w Dw ![s, ζ 0, ζ 1, ζ 2]
      let A := rmBdnkSymbol c w Dw (Pi.single 0 1)
      let B := (1 / 2 : ℝ) • (P 1 - P (-1))
      let C := P 0
      IsUnit A ∧ ∃ S : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ, IsUnit S ∧
        (∃ d : Fin 4 ⊕ Fin 4 → ℝ, S⁻¹ * Matrix.fromBlocks 0 1 (-(A⁻¹ * C)) (-(A⁻¹ * B)) * S =
          Matrix.diagonal d) ∧
        (∑ i, ∑ j, |S i j|) * (∑ i, ∑ j, |S⁻¹ i j|) ≤ K)

/-- **Bemfica–Disconzi–Noronha theorem (2018–2022), Minkowski background.** Let the transport
coefficients be smooth and satisfy the BDN causality and strong hyperbolicity conditions on an
open interval `I` of energy densities. Then:
(a) causality in the full nonlinear regime: two smooth solutions of `∂_μ T^{μν} = 0` on
`[0, T] × ℝ³` with states in `I` whose data `(w, ∂_t w)` agree on a ball `B(x₀, R)` at `t = 0`
agree on its future domain of dependence `{|x - x₀| < R - t}` for the light cones of `η`;
(b) local well-posedness: smooth data `(w₀, w₁)` with `ε₀` in a compact subset of `I`, equal to a
constant equilibrium outside a compact set, have a smooth solution on `[0, T) × ℝ³` for some
`T > 0`, unique there; smooth up to `t = 0` means smooth on a neighbourhood of the slab. Coupling to
Einstein's equations in harmonic gauge, the Gevrey and Sobolev classes of the original papers, the
particle current and the linear stability of equilibria are not part of this module.

Sources: F. S. Bemfica, M. M. Disconzi and J. Noronha, Causality and existence of solutions of
relativistic viscous fluid dynamics with gravity, Phys. Rev. D 98 (2018), 104064; Nonlinear
causality of general first-order relativistic viscous hydrodynamics, Phys. Rev. D 100 (2019),
104020; First-order general-relativistic viscous fluid dynamics, Phys. Rev. X 12 (2022),
021044. -/
public theorem_wanted bemfica_disconzi_noronha_causal_viscous_hydrodynamics
    (c : rmBdnkCoefficients) (I : Set ℝ) (hI : IsOpen I)
    (hc : ContDiffOn ℝ ∞ c.P I ∧ ContDiffOn ℝ ∞ c.eta I ∧ ContDiffOn ℝ ∞ c.zeta I ∧
      ContDiffOn ℝ ∞ c.tauE I ∧ ContDiffOn ℝ ∞ c.tauP I ∧ ContDiffOn ℝ ∞ c.tauQ I ∧
      ContDiffOn ℝ ∞ c.betaE I)
    (hBDN : rmBdnkCausalHyperbolic c I) :
    (∀ (T R : ℝ) (x₀ : Fin 3 → ℝ) (w w' : (Fin 4 → ℝ) → Fin 4 → ℝ),
      (∀ a, ContDiff ℝ ∞ (fun X => w X a)) → (∀ a, ContDiff ℝ ∞ (fun X => w' X a)) →
      (∀ X, 0 ≤ X 0 → X 0 ≤ T → w X 0 ∈ I ∧ w' X 0 ∈ I ∧
        ∀ ν, rmBdnkResidual c w X ν = 0 ∧ rmBdnkResidual c w' X ν = 0) →
      (∀ x, bhEuclidRadius (x - x₀) < R → w (bhSpacetimePoint 0 x) = w' (bhSpacetimePoint 0 x) ∧
        ∀ a, pd 0 (fun Y => w Y a) (bhSpacetimePoint 0 x) =
          pd 0 (fun Y => w' Y a) (bhSpacetimePoint 0 x)) →
      ∀ t x, 0 ≤ t → t ≤ T → bhEuclidRadius (x - x₀) < R - t →
        w (bhSpacetimePoint t x) = w' (bhSpacetimePoint t x)) ∧
    ∀ (w₀ w₁ : (Fin 3 → ℝ) → Fin 4 → ℝ) (K : Set ℝ), IsCompact K → K ⊆ I →
      (∀ a, ContDiff ℝ ∞ (fun x => w₀ x a)) → (∀ a, ContDiff ℝ ∞ (fun x => w₁ x a)) →
      (∀ x, w₀ x 0 ∈ K) →
      (∃ (R : ℝ) (ε₀ : ℝ), ∀ x, R < bhEuclidRadius x → w₀ x = ![ε₀, 0, 0, 0] ∧ w₁ x = 0) →
      ∃ T > 0, ∃ w : (Fin 4 → ℝ) → Fin 4 → ℝ,
        (∃ O, IsOpen O ∧ {X | 0 ≤ X 0 ∧ X 0 < T} ⊆ O ∧
          ∀ a, ContDiffOn ℝ ∞ (fun X => w X a) O) ∧
        (∀ X, 0 ≤ X 0 → X 0 < T → w X 0 ∈ I ∧ ∀ ν, rmBdnkResidual c w X ν = 0) ∧
        (∀ x, w (bhSpacetimePoint 0 x) = w₀ x ∧
          ∀ a, pd 0 (fun Y => w Y a) (bhSpacetimePoint 0 x) = w₁ x a) ∧
        ∀ w' : (Fin 4 → ℝ) → Fin 4 → ℝ,
          (∃ O, IsOpen O ∧ {X | 0 ≤ X 0 ∧ X 0 < T} ⊆ O ∧
            ∀ a, ContDiffOn ℝ ∞ (fun X => w' X a) O) →
          (∀ X, 0 ≤ X 0 → X 0 < T → w' X 0 ∈ I ∧ ∀ ν, rmBdnkResidual c w' X ν = 0) →
          (∀ x, w' (bhSpacetimePoint 0 x) = w₀ x ∧
            ∀ a, pd 0 (fun Y => w' Y a) (bhSpacetimePoint 0 x) = w₁ x a) →
          ∀ X, 0 ≤ X 0 → X 0 < T → w' X = w X

end WantedExt.Physics.RelativisticMatter
