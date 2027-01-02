/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Limit

/-!
# Vanishing permeability and boundary exchange

The common subsequence supplies the four fields and their spatial derivatives. Use the
limiting equations to identify both time derivatives, retaining the initial conditions, and
the energy estimate to control the velocity along this same subsequence.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

namespace WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted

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
public theorem tendsto_vanishingPermeability (Ω : Set (E 3)) (hΩ : IsBoundedC3Domain Ω)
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
        ∑ i, bochnerSobolevNorm 1 2 (8 / 7) Ω T ((S (ns j)).Dv i)) atTop (𝓝 0) := by
  let W : Family M χ Ω T C := ⟨Ks, bs, φs, μs, σs, ps, vs, S, hK, hb, hK0, hb0, hC, hbound⟩
  obtain ⟨U⟩ := W.extract hΩ hT
  obtain ⟨L, hf, hm, hg, hp⟩ := U.solution hΩ hM hΓ hχ
  refine ⟨U.ns, U.mono, U.φ, U.μ, U.nutrient, U.p, L, U.phi.against, ?_, U.chem.against, ?_,
    U.nutr.against, ?_, U.pressure.against, ?_, ?_, ?_, W.velocity_limit.comp U.mono.tendsto_atTop⟩
  · rw [hf]
    exact fun m h => (U.dphi m h).against
  · rw [hm]
    exact fun m h => (U.dchem m h).against
  · rw [hg]
    exact fun m h => (U.dnutr m h).against
  · rw [hp]
    exact fun m h => (U.dp m h).against
  · exact fun _ hd hc hs _ _ h => U.phase_pair hΩ L.φ_time h hd hc (hs.trans Ioo_subset_Iio_self)
  · exact fun _ hd hc hs _ _ h => U.nutrient_pair hΩ L.σ_time h hd hc (hs.trans Ioo_subset_Iio_self)

end WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted
