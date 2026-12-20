/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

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

/-- **Vanishing-permeability limit of the Cahn–Hilliard–Darcy tumour model** (Garcke and Lam,
Theorem 2.3). Let `Ω ⊆ ℝ³` be a bounded domain with `C³` boundary (`IsBoundedC3Domain Ω`), let
`T > 0`, let the data `M` satisfy Assumption 2.1 (A4) and (A6) (`DataAssumptions M Ω T`) with
`Γ_v = 0`, and let `χ` satisfy `CoefficientAssumptions M χ`. Let `Kₙ, bₙ ∈ (0, 1]` tend to `0`,
and let `Sₙ` be weak solutions with the regularity (2.13) (`RegularWeakSolution` with exponents
`8/5, 5, 5/4, 8/5, 8/7`) for the parameters `Kₙ`, `χ`, `bₙ`, with components `φₙ, μₙ, σₙ, pₙ`
and velocity `vₙ`, whose estimate quantities (2.14) (`normSum`) are bounded by one finite
constant `C`. Then along a subsequence `nⱼ` there is a limit `(φ, μ, σ, p)` that solves the
Cahn–Hilliard–nutrient system without convection: a `RegularWeakSolution` with `K = 0`, `b = 0`
and velocity `0` (so `v = -K(…) = 0`, and with `Γ_v = 0` the pressure equation is
`∫ ∇p · ∇ζ = ∫ (μ + χ σ) ∇φ · ∇ζ`), with `∂ₜφ, ∂ₜσ ∈ L²(0, T; (H¹)*)`, the nutrient equation
tested against `H¹`, `p ∈ L^{8/5}(0, T; H¹ ∩ L²₀) ∩ L^{8/7}(0, T; H²)`, and `φ(0) = φ₀`,
`σ(0) = σ₀`. Moreover `φₙⱼ, μₙⱼ, σₙⱼ, pₙⱼ` and their weak derivatives of orders up to `3`, `1`,
`1` and `2` converge to those of the limit against test functions on `(0, T) × Ω`, the pairings
`∫₀ᵀ θ ⟨∂ₜφₙⱼ, ζ⟩` (`ζ ∈ H¹`) and `∫₀ᵀ θ ⟨∂ₜσₙⱼ, ζ⟩` (`ζ ∈ W^{1,5}`) converge for
`θ ∈ C_c^∞((0, T))`, and the velocity tends to `0` strongly:
`∑ᵢ ‖vₙⱼ,ᵢ‖_{L²(L²)} + ∑ᵢ ‖vₙⱼ,ᵢ‖_{L^{8/7}(H¹)} → 0`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.3 and Section 6.1. -/
public theorem_wanted tendsto_vanishingPermeability (Ω : Set (E 3)) (hΩ : IsBoundedC3Domain Ω)
    (T : ℝ) (hT : 0 < T) (M : Model 3) (hM : DataAssumptions M Ω T)
    (hΓ : ∀ t x, M.Γv t x = 0) (χ : ℝ) (hχ : CoefficientAssumptions M χ) (Ks bs : ℕ → ℝ)
    (hK : ∀ n, 0 < Ks n ∧ Ks n ≤ 1) (hb : ∀ n, 0 < bs n ∧ bs n ≤ 1)
    (hK0 : Tendsto Ks atTop (𝓝 0)) (hb0 : Tendsto bs atTop (𝓝 0))
    (φs μs σs ps : ℕ → ℝ → E 3 → ℝ) (vs : ℕ → Fin 3 → ℝ → E 3 → ℝ)
    (S : ∀ n, RegularWeakSolution M (Ks n) χ (bs n) Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7)
      (φs n) (μs n) (σs n) (ps n) (vs n))
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (φ μ σ p : ℝ → E 3 → ℝ)
      (L : RegularWeakSolution M 0 χ 0 Ω T 2 2 2 (8 / 5) (8 / 7) φ μ σ p fun _ _ _ => 0),
      TendstoAgainstTest Ω T (fun j => φs (ns j)) φ ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 3 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dφ α) (L.Dφ α)) ∧
      TendstoAgainstTest Ω T (fun j => μs (ns j)) μ ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 1 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dμ α) (L.Dμ α)) ∧
      TendstoAgainstTest Ω T (fun j => σs (ns j)) σ ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 1 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dσ α) (L.Dσ α)) ∧
      TendstoAgainstTest Ω T (fun j => ps (ns j)) p ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 2 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dp α) (L.Dp α)) ∧
      (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
        ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ), IsSobolevWitness 1 2 Ω ζ Dζ →
          Tendsto (fun j => ∫ t in Ioo 0 T, θ t * (S (ns j)).φt t ζ) atTop
            (𝓝 (∫ t in Ioo 0 T, θ t * L.φt t ζ))) ∧
      (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
        ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ), IsSobolevWitness 1 5 Ω ζ Dζ →
          Tendsto (fun j => ∫ t in Ioo 0 T, θ t * (S (ns j)).σt t ζ) atTop
            (𝓝 (∫ t in Ioo 0 T, θ t * L.σt t ζ))) ∧
      Tendsto (fun j => ∑ i, eLpNorm (fun t => eLpNorm (vs (ns j) i t) 2 (volume.restrict Ω)) 2
          (volume.restrict (Ioo 0 T)) +
        ∑ i, bochnerSobolevNorm 1 2 (8 / 7) Ω T ((S (ns j)).Dv i)) atTop (𝓝 0)

/-- **Vanishing-chemotaxis limit of the Cahn–Hilliard–Darcy tumour model** (Garcke and Lam,
Theorem 2.4). Let `Ω ⊆ ℝ³` be a bounded domain with `C³` boundary (`IsBoundedC3Domain Ω`), let
`T > 0`, let the data `M` satisfy Assumption 2.1 (A4) and (A6) (`DataAssumptions M Ω T`), and let
`K > 0`. Let `χₙ ≤ 1` with `CoefficientAssumptions M χₙ` and `bₙ ∈ (0, 1]` tend to `0`, and let
`Sₙ` be weak solutions with the regularity (2.13) (`RegularWeakSolution` with exponents
`8/5, 5, 5/4, 8/5, 8/7`) for the parameters `K`, `χₙ`, `bₙ`, with components
`φₙ, μₙ, σₙ, pₙ` and velocity `vₙ`, whose estimate quantities (2.14) (`normSum`) are bounded by
one finite constant `C`. Then along a subsequence `nⱼ` there is a limit `(φ, μ, σ, v, p)` that
is a weak solution with the regularity (2.13) of the Cahn–Hilliard–Darcy system without
chemotaxis and active transport (`χ = 0`) and without the boundary exchange (`b = 0`), with the
same exponents and the initial conditions attained as in Definition 2.1, such that
`φₙⱼ, μₙⱼ, σₙⱼ, pₙⱼ`, the velocity components `vₙⱼ,ᵢ` and their weak derivatives of orders up
to `3`, `1`, `1`, `2` and `1` converge to those of the limit against test functions on
`(0, T) × Ω`, and the pairings `∫₀ᵀ θ ⟨∂ₜφₙⱼ, ζ⟩`, `∫₀ᵀ θ ∫_Ω φₙⱼ vₙⱼ · ∇ζ` (`ζ ∈ H¹`) and
`∫₀ᵀ θ ⟨∂ₜσₙⱼ, ζ⟩`, `∫₀ᵀ θ ∫_Ω σₙⱼ vₙⱼ · ∇ζ` (`ζ ∈ W^{1,5}`) converge to those of the limit for
`θ ∈ C_c^∞((0, T))`: the weak convergence of `div (φₙⱼ vₙⱼ)` and `div (σₙⱼ vₙⱼ)`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.4 and Section 6.2. -/
public theorem_wanted tendsto_vanishingChemotaxis (Ω : Set (E 3)) (hΩ : IsBoundedC3Domain Ω)
    (T : ℝ) (hT : 0 < T) (M : Model 3) (hM : DataAssumptions M Ω T) (K : ℝ) (hK : 0 < K)
    (χs bs : ℕ → ℝ) (hχ : ∀ n, CoefficientAssumptions M (χs n) ∧ χs n ≤ 1)
    (hb : ∀ n, 0 < bs n ∧ bs n ≤ 1) (hχ0 : Tendsto χs atTop (𝓝 0))
    (hb0 : Tendsto bs atTop (𝓝 0))
    (φs μs σs ps : ℕ → ℝ → E 3 → ℝ) (vs : ℕ → Fin 3 → ℝ → E 3 → ℝ)
    (S : ∀ n, RegularWeakSolution M K (χs n) (bs n) Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7)
      (φs n) (μs n) (σs n) (ps n) (vs n))
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ)
      (L : RegularWeakSolution M K 0 0 Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7) φ μ σ p v),
      TendstoAgainstTest Ω T (fun j => φs (ns j)) φ ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 3 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dφ α) (L.Dφ α)) ∧
      TendstoAgainstTest Ω T (fun j => μs (ns j)) μ ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 1 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dμ α) (L.Dμ α)) ∧
      TendstoAgainstTest Ω T (fun j => σs (ns j)) σ ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 1 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dσ α) (L.Dσ α)) ∧
      TendstoAgainstTest Ω T (fun j => ps (ns j)) p ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 2 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dp α) (L.Dp α)) ∧
      (∀ i, TendstoAgainstTest Ω T (fun j => vs (ns j) i) (v i)) ∧
      (∀ i, ∀ α : Fin 3 → ℕ, ∑ k, α k ≤ 1 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dv i α) (L.Dv i α)) ∧
      (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
        ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ), IsSobolevWitness 1 2 Ω ζ Dζ →
          Tendsto (fun j => ∫ t in Ioo 0 T, θ t * (S (ns j)).φt t ζ) atTop
              (𝓝 (∫ t in Ioo 0 T, θ t * L.φt t ζ)) ∧
            Tendsto (fun j => ∫ t in Ioo 0 T, θ t * ∫ x in Ω,
                φs (ns j) t x * ∑ i, vs (ns j) i t x * Dζ (Pi.single i 1) x) atTop
              (𝓝 (∫ t in Ioo 0 T, θ t * ∫ x in Ω,
                φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x))) ∧
      (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
        ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ), IsSobolevWitness 1 5 Ω ζ Dζ →
          Tendsto (fun j => ∫ t in Ioo 0 T, θ t * (S (ns j)).σt t ζ) atTop
              (𝓝 (∫ t in Ioo 0 T, θ t * L.σt t ζ)) ∧
            Tendsto (fun j => ∫ t in Ioo 0 T, θ t * ∫ x in Ω,
                σs (ns j) t x * ∑ i, vs (ns j) i t x * Dζ (Pi.single i 1) x) atTop
              (𝓝 (∫ t in Ioo 0 T, θ t * ∫ x in Ω,
                σ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x)))

end WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted
