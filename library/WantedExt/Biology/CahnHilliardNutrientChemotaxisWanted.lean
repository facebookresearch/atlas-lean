/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain

/-!
# Global weak solutions of the Cahn–Hilliard–nutrient tumour model

The nutrient evolves in time and exchanges mass through the boundary. In contrast to the
Cahn–Hilliard–Darcy model, there is no velocity or pressure equation here.

## References

* [H. Garcke and K. F. Lam, *Well-posedness of a Cahn–Hilliard system modelling tumour
  growth with chemotaxis and active transport* (arXiv:1511.06143v2, §§1–2)][garckeLam2016nutrient].
-/

namespace WantedExt.Biology.CahnHilliardNutrientChemotaxisWanted

open MeasureTheory Set
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
  (IsBochnerSobolev IsSobolevWitness IsTraceOn IsWeakTimeDerivDual surfaceMeasure)

/-- **Global existence for the Cahn–Hilliard–nutrient tumour model.** In any dimension `d ≥ 1`,
let `Ω ⊆ ℝᵈ` be a bounded, nonempty, connected open set with Lipschitz boundary `Γ` and `T > 0`.
Assume:

* `λ_p, λ_a, λ_c, χ_φ ≥ 0` and `χ_σ, A, B, K > 0`;
* `φ₀ ∈ H¹(Ω)`, `σ₀ ∈ L²(Ω)` and `σ_∞ ∈ L²(0,T; L²(Γ))`, the latter expressed using the
  product of time Lebesgue measure and surface measure;
* `m, n, h, D : ℝ → ℝ` are continuous and `m₀ ≤ m ≤ m₁`, `n₀ ≤ n ≤ n₁`, `D₀ ≤ D ≤ D₁`,
  `0 ≤ h ≤ h_∞` everywhere for positive constants `m₀, m₁, n₀, n₁, D₀, D₁, h_∞`.
  Assumption 2.1 (A3) includes `D` for the quasi-static system; it does not enter (1.1);
* `Ψ : ℝ → ℝ` is nonnegative and continuously differentiable with globally Lipschitz derivative.
  For some `R₁, R₂, R₃ > 0`, every `r ∈ ℝ` satisfies `Ψ(r) ≥ R₁ |r|² − R₂` and
  `|Ψ′(r)| ≤ R₃ (1 + |r|)`, and `A > 2 χ_φ² / (χ_σ R₁)`.

Then there is a weak solution of (1.1): an order parameter `φ`, chemical potential `μ` and
nutrient `σ` in `L²(0,T; H¹(Ω))` with spatial weak derivative witnesses `Dφ`, `Dμ`, `Dσ`.
Moreover `φ ∈ L∞(0,T; H¹(Ω))`, `σ ∈ L∞(0,T; L²(Ω))` and both `φ, σ ∈ H¹(0,T; (H¹(Ω))*)`.
For `u = φ, σ` the time derivative pairings against `z ∈ H¹(Ω)` are measurable up to null sets
and the dual norms are square-integrable. With `u₀ = φ₀, σ₀` respectively, the initial values
enter through `−∫₀ᵀ θ′(t) ∫_Ω u(t) z dt − θ(0) ∫_Ω u₀ z = ∫₀ᵀ θ(t) ⟨∂ₜu(t),z⟩ dt` for every
such `z` and smooth `θ` compactly supported in `(-∞,T)`.

For almost every time there is a trace `s` of `σ` on `Γ` and, for every `z ∈ H¹(Ω)`:

* `⟨∂ₜφ,z⟩ = ∫_Ω (−m(φ) ∇μ · ∇z + (λ_p σ − λ_a) h(φ) z)`;
* `∫_Ω μ z = ∫_Ω (A Ψ′(φ) z + B ∇φ · ∇z − χ_φ σ z)`;
* for every trace `g` of `z`, `⟨∂ₜσ,z⟩ = ∫_Ω (−n(φ) (χ_σ ∇σ − χ_φ ∇φ) · ∇z − λ_c σ h(φ) z)`
  `+ ∫_Γ K (σ_∞ − s) g dℋ^{d−1}`.

Traces are `L²(Γ)` limits of restrictions of compactly supported smooth approximants converging
in `H¹(Ω)`. Surface measure is normalized Hausdorff measure. The witness formulation adapts
`Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis.WeakSolution`.

Source: [H. Garcke and K. F. Lam, *Well-posedness of a Cahn–Hilliard system modelling tumour
growth with chemotaxis and active transport* (arXiv:1511.06143v2, (1.1), Assumption 2.1
(A1)–(A4), Definition 2.1, (2.6a)–(2.6c) and Theorem 2.1, pp. 6–7)][garckeLam2016nutrient]. -/
public theorem_wanted exists_weakSolution {d : ℕ} (Ω : Set (E d)) (T : ℝ)
    (lamP lamA lamC χφ χσ A B K : ℝ) (m n h D Ψ : ℝ → ℝ)
    (φ₀ σ₀ : E d → ℝ) (σInfty : ℝ → E d → ℝ) :
    0 < d → IsConnected Ω → IsBoundedLipschitzDomain Ω → 0 < T →
    0 ≤ lamP → 0 ≤ lamA → 0 ≤ lamC → 0 ≤ χφ → 0 < χσ → 0 < A → 0 < B → 0 < K →
    (∃ Dφ₀, IsSobolevWitness 1 2 Ω φ₀ Dφ₀) → MemLp σ₀ 2 (volume.restrict Ω) →
    MemLp (Function.uncurry σInfty) 2 ((volume.restrict (Ioo 0 T)).prod (surfaceMeasure Ω)) →
    Continuous m → Continuous n → Continuous h → Continuous D →
    (∃ m₀ m₁ n₀ n₁ D₀ D₁ hInfty : ℝ,
      0 < m₀ ∧ 0 < m₁ ∧ 0 < n₀ ∧ 0 < n₁ ∧ 0 < D₀ ∧ 0 < D₁ ∧ 0 < hInfty ∧
      ∀ r, m₀ ≤ m r ∧ m r ≤ m₁ ∧ n₀ ≤ n r ∧ n r ≤ n₁ ∧ D₀ ≤ D r ∧ D r ≤ D₁ ∧
        0 ≤ h r ∧ h r ≤ hInfty) →
    (∀ r, 0 ≤ Ψ r) → ContDiff ℝ 1 Ψ → (∃ L, LipschitzWith L (deriv Ψ)) →
    (∃ R₁ R₂ R₃ : ℝ, 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧ 2 * χφ ^ 2 / (χσ * R₁) < A ∧
      ∀ r, R₁ * |r| ^ 2 - R₂ ≤ Ψ r ∧ |deriv Ψ r| ≤ R₃ * (1 + |r|)) →
    ∃ (φ μ σ : ℝ → E d → ℝ) (Dφ Dμ Dσ : (Fin d → ℕ) → ℝ → E d → ℝ),
      (IsBochnerSobolev 1 2 2 Ω T φ Dφ ∧ IsBochnerSobolev 1 2 2 Ω T μ Dμ ∧
        IsBochnerSobolev 1 2 2 Ω T σ Dσ ∧
        ∃ φt σt : ℝ → (E d → ℝ) → ℝ,
          IsWeakTimeDerivDual 2 2 Ω T φ φ₀ φt ∧ IsWeakTimeDerivDual 2 2 Ω T σ σ₀ σt ∧
          ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∃ s : E d → ℝ,
            IsTraceOn 2 Ω (σ t) (fun α => Dσ α t) s ∧
            ∀ (z : E d → ℝ) (Dz : (Fin d → ℕ) → E d → ℝ), IsSobolevWitness 1 2 Ω z Dz →
              (φt t z = ∫ x in Ω,
                (-(m (φ t x) * ∑ i, Dμ (Pi.single i 1) t x * Dz (Pi.single i 1) x) +
                  (lamP * σ t x - lamA) * h (φ t x) * z x)) ∧
              ((∫ x in Ω, μ t x * z x) = ∫ x in Ω, (A * deriv Ψ (φ t x) * z x +
                B * (∑ i, Dφ (Pi.single i 1) t x * Dz (Pi.single i 1) x) - χφ * σ t x * z x)) ∧
              ∀ g : E d → ℝ, IsTraceOn 2 Ω z Dz g →
                σt t z = (∫ x in Ω, (-(n (φ t x) * ∑ i, (χσ * Dσ (Pi.single i 1) t x -
                  χφ * Dφ (Pi.single i 1) t x) * Dz (Pi.single i 1) x) -
                  lamC * σ t x * h (φ t x) * z x)) +
                  ∫ x, K * (σInfty t x - s x) * g x ∂(surfaceMeasure Ω)) ∧
      IsBochnerSobolev 1 2 ⊤ Ω T φ Dφ ∧ IsBochnerSobolev 0 2 ⊤ Ω T σ Dσ

end WantedExt.Biology.CahnHilliardNutrientChemotaxisWanted
