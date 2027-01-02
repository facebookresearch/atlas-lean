/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisTendstoVanishingChemotaxis

/-!
# Global weak solutions and singular limits of the Cahn–Hilliard–Darcy tumour model

The existence theorems in three and two dimensions and the limits of vanishing permeability and
vanishing chemotaxis of H. Garcke and K. F. Lam for the Cahn–Hilliard–Darcy tumour model of
`Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis`.

The estimate (2.14) is stated through `RegularWeakSolution.normSum`, with a constant that does not
depend on the solution and is uniform in the parameters `b`, `χ` (and `K` when `Γ_v = 0`) on the
ranges written in each statement. The weak and weak-* convergences of the limit theorems are
stated for the uniformly bounded sequences of the hypotheses as convergence of the integrals
against test functions on `(0, T) × Ω` (`TendstoAgainstTest`), of every weak spatial derivative
witness in the estimate, and of the time-derivative and convection pairings against products
`θ(t) ζ(x)`.

## References

* H. Garcke and K. F. Lam, *Global weak solutions and asymptotic limits of a Cahn–Hilliard–Darcy
  system modelling tumour growth*, arXiv:1608.08758v2 (2016), https://arxiv.org/abs/1608.08758:
  Definition 2.1, Theorems 2.1–2.4, Sections 6 and 7.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted

/-- **Global weak solutions of the Cahn–Hilliard–Darcy tumour model in three dimensions, with a
uniform energy bound** (Garcke and Lam, Theorem 2.1). Let `Ω ⊆ ℝ³` be a bounded domain with `C³`
boundary (`IsBoundedC3Domain Ω`), let `T > 0`, and let the data `M` satisfy Assumption 2.1 (A4)
and (A6) on `Ω` and `(0, T)` (`DataAssumptions M Ω T`). Then:

1. for every permeability `K > 0`, boundary constant `b > 0` and chemotaxis coefficient `χ` for
   which the coefficients satisfy (A1), (A2), (A3) and (A5) (`CoefficientAssumptions M χ`),
   there is a weak solution `(φ, μ, σ, v, p)` in the sense of Definition 2.1 with the regularity
   (2.13): a `RegularWeakSolution` with `sφ = 8/5`, `ℓ = 5`, `sσ = 5/4`, `kp = 8/5`, `q = 8/7`;
2. for every `χ₁ ≤ 1` with `CoefficientAssumptions M χ₁` and every `K > 0` there is a finite
   constant `C` such that for all `b ∈ (0, 1]` and `χ ∈ (0, χ₁]` there is such a solution whose
   estimate quantity (2.14) (`normSum`) is at most `C`;
3. if `Γ_v = 0`, then for every `χ₁ ≤ 1` with `CoefficientAssumptions M χ₁` there is a finite
   constant `C` such that for all `K, b ∈ (0, 1]` and `χ ∈ (0, χ₁]` there is such a solution with
   `normSum ≤ C`.

Uniformity in `χ` is stated on `(0, χ₁]` for a `χ₁ ≤ 1` at which (A5), including
`A > 2 χ₁² / (D R₁)`, holds.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.1 (with Definition 2.1, (2.13)
and (2.14)); the uniformity of the constants is the convention for `𝓔` stated at the start of
Section 4. -/
public theorem_wanted exists_weakSolution_three (Ω : Set (E 3)) (hΩ : IsBoundedC3Domain Ω)
    (T : ℝ) (hT : 0 < T) (M : Model 3) (hM : DataAssumptions M Ω T) :
    (∀ K χ b : ℝ, 0 < K → 0 < b → CoefficientAssumptions M χ →
      ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ),
        Nonempty (RegularWeakSolution M K χ b Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7)
          φ μ σ p v)) ∧
    (∀ χ₁ : ℝ, χ₁ ≤ 1 → CoefficientAssumptions M χ₁ → ∀ K : ℝ, 0 < K →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b χ : ℝ, 0 < b → b ≤ 1 → 0 < χ → χ ≤ χ₁ →
        ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ)
          (S : RegularWeakSolution M K χ b Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7) φ μ σ p v),
          S.normSum ≤ C) ∧
    ((∀ t x, M.Γv t x = 0) → ∀ χ₁ : ℝ, χ₁ ≤ 1 → CoefficientAssumptions M χ₁ →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ K b χ : ℝ, 0 < K → K ≤ 1 → 0 < b → b ≤ 1 → 0 < χ → χ ≤ χ₁ →
        ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ)
          (S : RegularWeakSolution M K χ b Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7) φ μ σ p v),
          S.normSum ≤ C)

/-- **Global weak solutions of the Cahn–Hilliard–Darcy tumour model in two dimensions** (Garcke
and Lam, Theorem 2.2). Let `Ω ⊆ ℝ²` be a bounded domain with `C³` boundary
(`IsBoundedC3Domain Ω`), let `T > 0`, and let the data `M` satisfy Assumption 2.1 (A4) and (A6)
on `Ω` and `(0, T)` (`DataAssumptions M Ω T`). Call exponents admissible when `1 ≤ k < 2`,
`1 ≤ q < 4/3`, `1 < r < 8/7` and `4/3 ≤ w < 2`. Then:

1. for every `K > 0`, `b > 0` and `χ` with `CoefficientAssumptions M χ` there is one quintuple
   `(φ, μ, σ, v, p)` that, for all admissible `k, q, r, w`, is a `RegularWeakSolution` with
   `sφ = w`, `ℓ = 2`, `sσ = r`, `kp = k` and `q`: it solves the weak formulation of
   Definition 2.1 with the nutrient equation tested against `H¹`, with
   `φ ∈ W^{1,w}(0, T; (H¹)*)`, `σ ∈ W^{1,r}(0, T; (H¹)*)`,
   `p ∈ L^k(0, T; H¹ ∩ L²₀) ∩ L^q(0, T; H²)` and `v ∈ L^q(0, T; H¹)`, and attains
   `φ(0) = φ₀` and `σ(0) = σ₀` as in Definition 2.1;
2. (the analogue of the estimate (2.14)) for all admissible `k, q, r, w`, every `χ₁ ≤ 1` with
   `CoefficientAssumptions M χ₁` and every `K > 0` there is a finite constant `C` such that for
   all `b ∈ (0, 1]` and `χ ∈ (0, χ₁]` there is such a solution with `normSum ≤ C`;
3. if `Γ_v = 0`, then for all admissible `k, q, r, w` and every `χ₁ ≤ 1` with
   `CoefficientAssumptions M χ₁` there is a finite constant `C` such that for all
   `K, b ∈ (0, 1]` and `χ ∈ (0, χ₁]` there is such a solution with `normSum ≤ C`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.2 and Section 7 (Lemma 7.1 and
the estimates that follow it). -/
public theorem_wanted exists_weakSolution_two (Ω : Set (E 2)) (hΩ : IsBoundedC3Domain Ω)
    (T : ℝ) (hT : 0 < T) (M : Model 2) (hM : DataAssumptions M Ω T) :
    (∀ K χ b : ℝ, 0 < K → 0 < b → CoefficientAssumptions M χ →
      ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ),
        ∀ k q r w : ℝ, 1 ≤ k → k < 2 → 1 ≤ q → q < 4 / 3 → 1 < r → r < 8 / 7 →
          4 / 3 ≤ w → w < 2 →
          Nonempty (RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
            (ENNReal.ofReal k) (ENNReal.ofReal q) φ μ σ p v)) ∧
    (∀ k q r w : ℝ, 1 ≤ k → k < 2 → 1 ≤ q → q < 4 / 3 → 1 < r → r < 8 / 7 →
      4 / 3 ≤ w → w < 2 →
      ∀ χ₁ : ℝ, χ₁ ≤ 1 → CoefficientAssumptions M χ₁ → ∀ K : ℝ, 0 < K →
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b χ : ℝ, 0 < b → b ≤ 1 → 0 < χ → χ ≤ χ₁ →
          ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ)
            (S : RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
              (ENNReal.ofReal k) (ENNReal.ofReal q) φ μ σ p v),
            S.normSum ≤ C) ∧
    ((∀ t x, M.Γv t x = 0) →
      ∀ k q r w : ℝ, 1 ≤ k → k < 2 → 1 ≤ q → q < 4 / 3 → 1 < r → r < 8 / 7 →
        4 / 3 ≤ w → w < 2 →
        ∀ χ₁ : ℝ, χ₁ ≤ 1 → CoefficientAssumptions M χ₁ →
          ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ K b χ : ℝ, 0 < K → K ≤ 1 → 0 < b → b ≤ 1 → 0 < χ →
            χ ≤ χ₁ →
            ∃ (φ μ σ p : ℝ → E 2 → ℝ) (v : Fin 2 → ℝ → E 2 → ℝ)
              (S : RegularWeakSolution M K χ b Ω T (ENNReal.ofReal w) 2 (ENNReal.ofReal r)
                (ENNReal.ofReal k) (ENNReal.ofReal q) φ μ σ p v),
              S.normSum ≤ C)

end WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted
