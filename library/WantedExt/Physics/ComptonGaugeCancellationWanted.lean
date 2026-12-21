/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Physlib.Relativity.MinkowskiMatrix

/-! # Gauge cancellation in the lowest-order Compton amplitude -/

open Matrix
open scoped BigOperators

namespace WantedExt.Physics

public noncomputable def comptonSlash
    (γ : (Fin 1 ⊕ Fin 3) → Matrix (Fin 4) (Fin 4) ℂ)
    (a : (Fin 1 ⊕ Fin 3) → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, ∑ ν, ((minkowskiMatrix μ ν : ℂ) * a μ) • γ ν

/-- **Gauge cancellation in the lowest-order Compton amplitude.** Let the arbitrary complex
`4 × 4` matrices `γ` satisfy the Clifford relation for `η = diag(1, -1, -1, -1)`.
Four-vector coordinates use `Fin 1 ⊕ Fin 3`, with time coordinate `Sum.inl 0`;
`comptonSlash γ a = ∑ μ, ∑ ν, η μ ν * a μ • γ ν` permits complex polarizations.
Let `m > 0`, let real momenta satisfy `p₁ + q₁ + q₂ = p₂`, and let spinors satisfy
`slash(p₁) u₁ = m u₁` and `bar₂ slash(p₂) = m bar₂`, where `bar₂ = u₂† γ⁰`.
Both photon momenta are counted as absorbed; an emitted momentum `k` has `q = -k`.
Assume `(p₁ + q₁)² ≠ m²` and `(p₁ + q₂)² ≠ m²`, with Minkowski squares.
Set `Dⱼ = slash(p₁) + slash(qⱼ) - m I` and
`M(e₁, e₂) = slash(e₂) D₁⁻¹ slash(e₁) + slash(e₁) D₂⁻¹ slash(e₂)`.
For every complex polarization `e`, both `bar₂ M(e, q₂) u₁ = 0` and
`bar₂ M(q₁, e) u₁ = 0`. No photon mass-shell or transversality assumptions, spin sums,
spinor normalization, or nonzero-spinor assumptions are imposed.

Sources: R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Physical Review
76 (1949), 769–789, §4, Eq. (15), p. 776, and §8, pp. 780–781, including Eq. (34),
https://doi.org/10.1103/PhysRev.76.769;
published scan: https://authors.library.caltech.edu/records/ppc9p-p4r89.
J. C. Ward, *An Identity in Quantum Electrodynamics*, Physical Review 78 (1950), 182,
https://doi.org/10.1103/PhysRev.78.182. -/
public theorem_wanted compton_gauge_cancellation
    (γ : (Fin 1 ⊕ Fin 3) → Matrix (Fin 4) (Fin 4) ℂ)
    (hClifford : ∀ μ ν, γ μ * γ ν + γ ν * γ μ =
      (2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
    (m : ℝ) (hm : 0 < m) (p₁ p₂ q₁ q₂ : (Fin 1 ⊕ Fin 3) → ℝ)
    (hMomentum : p₁ + q₁ + q₂ = p₂) (u₁ u₂ : Fin 4 → ℂ)
    (hDiracIn : comptonSlash γ (fun μ => (p₁ μ : ℂ)) *ᵥ u₁ = (m : ℂ) • u₁)
    (hDiracOut : (star u₂ ᵥ* γ (Sum.inl 0)) ᵥ*
      comptonSlash γ (fun μ => (p₂ μ : ℂ)) =
        (m : ℂ) • (star u₂ ᵥ* γ (Sum.inl 0)))
    (hOffPole₁ : dotProduct (p₁ + q₁) (minkowskiMatrix *ᵥ (p₁ + q₁)) ≠ m ^ 2)
    (hOffPole₂ : dotProduct (p₁ + q₂) (minkowskiMatrix *ᵥ (p₁ + q₂)) ≠ m ^ 2) :
    let bar₂ : Fin 4 → ℂ := star u₂ ᵥ* γ (Sum.inl 0)
    let D₁ := comptonSlash γ (fun μ => (p₁ μ : ℂ)) +
      comptonSlash γ (fun μ => (q₁ μ : ℂ)) - (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    let D₂ := comptonSlash γ (fun μ => (p₁ μ : ℂ)) +
      comptonSlash γ (fun μ => (q₂ μ : ℂ)) - (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    let M := fun e₁ e₂ : (Fin 1 ⊕ Fin 3) → ℂ =>
      comptonSlash γ e₂ * D₁⁻¹ * comptonSlash γ e₁ +
        comptonSlash γ e₁ * D₂⁻¹ * comptonSlash γ e₂
    ∀ e : (Fin 1 ⊕ Fin 3) → ℂ,
      dotProduct bar₂ (M e (fun μ => (q₂ μ : ℂ)) *ᵥ u₁) = 0 ∧
        dotProduct bar₂ (M (fun μ => (q₁ μ : ℂ)) e *ᵥ u₁) = 0

end WantedExt.Physics
