/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

/-!
# Weak formulation with Robin nutrient supply

This is the time-dependent nutrient system without a velocity or pressure field. The
three tests are quantified separately after choosing a single trace of the nutrient
at almost every time.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardNutrientRobin

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
  (IsBochnerSobolev IsSobolevWitness IsTraceOn IsWeakTimeDerivDual surfaceMeasure)

/-- **Weak solution with Robin nutrient supply.** For `Ω ⊆ ℝᵈ`, real `T` and coefficients,
boundary supply `σInfty(t, x)` on `(0,T) × ∂Ω` and functions `m, n, h, Ψ : ℝ → ℝ`, the
fields `φ, μ, σ` lie in `L²(0,T; H¹(Ω))` with witnesses for their weak spatial derivatives
through order one. The weak time derivatives of `φ` and `σ` have square-integrable `(H¹(Ω))*`
norms. Integration by parts in time encodes the initial values `φ₀, σ₀ ∈ L²(Ω)`.

At almost every time there is a trace `s` of `σ` for which the following hold independently
for all `H¹(Ω)` tests `z`, with spatial integrals over `Ω`:

* `⟨∂ₜφ,z⟩ = ∫ (−m(φ) ∇μ · ∇z + (λₚ σ − λₐ) h(φ) z)`;
* `∫ μ z = ∫ (A Ψ′(φ) z + B ∇φ · ∇z − χφ σ z)`;
* `⟨∂ₜσ,z⟩ = ∫ (−n(φ) (χσ ∇σ − χφ ∇φ) · ∇z − λ_c σ h(φ) z) + ∫_∂Ω K (σInfty − s) g`
  for every trace `g` of `z`.

Traces use smooth compactly supported approximants and the normalized Hausdorff measure
of dimension `d - 1` (natural subtraction). Nonintegrable integrands have integral zero;
`deriv Ψ` is zero at points of nondifferentiability.

Source: [H. Garcke and K. F. Lam, *Well-posedness of a Cahn–Hilliard system modelling tumour
growth with chemotaxis and active transport* (arXiv:1511.06143v2, system (1.1), Definition 2.1,
(2.6a)–(2.6c), p. 7)][garckeLam2016nutrient]. -/
def WeakSolution {d : ℕ} (Ω : Set (E d)) (T : ℝ) (lamP lamA lamC χφ χσ A B K : ℝ)
    (m n h Ψ : ℝ → ℝ) (φ₀ σ₀ : E d → ℝ) (σInfty : ℝ → E d → ℝ)
    (φ μ σ : ℝ → E d → ℝ) : Prop :=
  ∃ (Dφ Dμ Dσ : (Fin d → ℕ) → ℝ → E d → ℝ) (φt σt : ℝ → (E d → ℝ) → ℝ),
    IsBochnerSobolev 1 2 2 Ω T φ Dφ ∧ IsBochnerSobolev 1 2 2 Ω T μ Dμ ∧
    IsBochnerSobolev 1 2 2 Ω T σ Dσ ∧
    IsWeakTimeDerivDual 2 2 Ω T φ φ₀ φt ∧ IsWeakTimeDerivDual 2 2 Ω T σ σ₀ σt ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∃ s : E d → ℝ,
      IsTraceOn 2 Ω (σ t) (fun α ↦ Dσ α t) s ∧
      (∀ z Dz, IsSobolevWitness 1 2 Ω z Dz →
        φt t z = ∫ x in Ω, (-(m (φ t x) * ∑ i, Dμ (Pi.single i 1) t x * Dz (Pi.single i 1) x) +
          (lamP * σ t x - lamA) * h (φ t x) * z x)) ∧
      (∀ z Dz, IsSobolevWitness 1 2 Ω z Dz →
        (∫ x in Ω, μ t x * z x) = ∫ x in Ω, (A * deriv Ψ (φ t x) * z x +
          B * (∑ i, Dφ (Pi.single i 1) t x * Dz (Pi.single i 1) x) - χφ * σ t x * z x)) ∧
      ∀ z Dz, IsSobolevWitness 1 2 Ω z Dz → ∀ g, IsTraceOn 2 Ω z Dz g →
        σt t z = (∫ x in Ω, (-(n (φ t x) * ∑ i, (χσ * Dσ (Pi.single i 1) t x -
          χφ * Dφ (Pi.single i 1) t x) * Dz (Pi.single i 1) x) - lamC * σ t x * h (φ t x) * z x)) +
          ∫ x, K * (σInfty t x - s x) * g x ∂(surfaceMeasure Ω)

end Domains.Biology.CancerGenomics.CahnHilliardNutrientRobin
