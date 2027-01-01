/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationOperator
public import MathlibExt.Analysis.FunctionalAnalysis.PositiveCompactEigenfunctional
public import MathlibExt.MeasureTheory.Function.L1PositiveDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A positive adjoint eigenfunctional on real L¹

A positive compact operator has a positive adjoint eigenfunctional at its positive Gelfand
radius. Ideal irreducibility rules out a nontrivial zero set for its `L∞` density.

## References

- [N. Gao, *On commuting and semi-commuting positive operators*
  (arXiv v1, §1, Theorem 1.1(i), p. 1)][gao2012positiveOperators].
- [S. Axler, *Measure, Integration & Real Analysis*
  (§9B, Theorem 9.42, p. 275)][axler2020measure].
-/

public section

namespace WantedExt.Biology.StrictlyPositiveEigenfunctionalWanted

open Filter MeasureTheory Set
open scoped ENNReal
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted
open Domains.Biology.Epidemiology.NextGenerationOperator

/-- For a σ-finite measure `μ`, a positive, compact, ideal-irreducible bounded real operator
`K` on `L¹(Ω, μ)` with positive spectral radius `R₀ = generationGrowth K` has a strictly
positive eigenfunctional for `R₀`. Its density is a single `ψ ∈ L∞(Ω, μ)`, positive
`μ`-almost everywhere, satisfying `∫ ψ · Kφ dμ = R₀ · ∫ ψ · φ dμ` for every `φ ∈ L¹(Ω, μ)`.

Source: H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, Berlin (1974),
§V.5. -/
theorem exists_strictly_positive_eigenfunctional
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hpos : IsPositive K) (hcompact : IsCompactOperator K)
    (hirr : IsIdealIrreducible K) (hr : 0 < generationGrowth K) :
    ∃ ψ : Lp ℝ ⊤ μ, (∀ᵐ ω ∂μ, 0 < ψ ω) ∧
      ∀ φ : Lp ℝ 1 μ,
        (∫ ω, ψ ω * (K φ) ω ∂μ) = generationGrowth K * ∫ ω, ψ ω * φ ω ∂μ := by
  let mass : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM
  have hmass (f : Lp ℝ 1 μ) (hf : 0 ≤ f) : mass f = ‖f‖ := by
    change L1.integralCLM f = ‖f‖
    rw [← L1.integral_eq, L1.integral_eq_integral, L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf] with x hx
    exact (Real.norm_of_nonneg hx).symm
  let hsmul : PosSMulMono ℝ (Lp ℝ 1 μ) := ⟨fun {c} hc {f₁ f₂} hf => by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [(Lp.coeFn_le _ _).mpr hf, Lp.coeFn_smul c f₁, Lp.coeFn_smul c f₂]
      with x hx h₁ h₂
    rw [h₁, h₂]
    exact mul_le_mul_of_nonneg_left hx hc⟩
  obtain ⟨F, hF0, hFpos, hEig⟩ :=
    ContinuousLinearMap.exists_nonneg_eigenfunctional_of_gelfandRadius_pos K hpos hcompact
      mass hmass hr
  obtain ⟨ψ, hψ, hF⟩ := exists_nonneg_Linfty_density_of_positiveL1Functional F hFpos
  have hψm : AEMeasurable (⇑ψ) μ := (Lp.aestronglyMeasurable ψ).aemeasurable
  let g := hψm.mk ψ
  have hg : Measurable g := hψm.measurable_mk
  have hψg : ⇑ψ =ᵐ[μ] g := hψm.ae_eq_mk
  let E : Set Ω := {x | g x = 0}
  have hEm : MeasurableSet E := hg (measurableSet_singleton (0 : ℝ))
  have hEcompl : 0 < μ Eᶜ := by
    by_contra! hnull
    have ha : ∀ᵐ x ∂μ, x ∈ E := by
      have hx : E ∈ ae μ := by
        rw [← compl_compl E, compl_mem_ae_iff]
        exact le_antisymm hnull zero_le
      exact hx
    apply hF0
    ext f
    rw [hF f]
    have hzero : (fun x => ψ x * f x) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [ha, hψg] with x hx hgx
      have hz : g x = 0 := hx
      simp [hgx, hz]
    simpa using integral_congr_ae hzero
  have hEzero : μ E = 0 := by
    by_contra hEnz
    obtain ⟨φ, hφ, hKφ⟩ := hirr E hEm (pos_iff_ne_zero.mpr hEnz) hEcompl
    have hφ' := (ae_restrict_iff' hEm.compl).mp hφ
    have hFabs : F |φ| = 0 := by
      rw [hF]
      have heq : (fun x => ψ x * |φ| x) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hψg, Lp.coeFn_abs φ, hφ'] with x hgx hAbs hφx
        by_cases hx : x ∈ E
        · have hz : g x = 0 := hx
          simp [hgx, hz]
        · have hz : φ x = 0 := hφx hx
          simp [hAbs, hz]
      simpa using integral_congr_ae heq
    have hKabs : 0 ≤ K |φ| := hpos _ (abs_nonneg _)
    have hInt : Integrable (fun x => ψ x * (K |φ|) x) μ :=
      memLp_one_iff_integrable.mp ((Lp.memLp ψ).fun_mul (r := 1) (Lp.memLp (K |φ|)))
    have hnonneg : 0 ≤ᵐ[μ] fun x => ψ x * (K |φ|) x := by
      filter_upwards [hψ, (Lp.coeFn_nonneg _).mpr hKabs] with x hx hx'
      exact mul_nonneg hx hx'
    have hIntZero : (∫ x, ψ x * (K |φ|) x ∂μ) = 0 := by
      rw [← hF, hEig, hFabs, mul_zero]
    have hprod := (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp hIntZero
    have hmono : Monotone K := (monotone_iff_map_nonneg K).mpr hpos
    have hle : |K φ| ≤ K |φ| := by
      refine abs_le'.mpr ⟨hmono (le_abs_self φ), ?_⟩
      simpa only [map_neg] using hmono (abs_le'.mp (le_refl |φ|)).2
    apply hKφ
    apply (ae_restrict_iff' hEm.compl).mpr
    filter_upwards [hprod, hψg, (Lp.coeFn_le _ _).mpr hle, Lp.coeFn_abs (K φ)]
      with x hpx hψx hlex hAbs hx
    have hgnz : g x ≠ 0 := hx
    have hKzero : (K |φ|) x = 0 := (mul_eq_zero.mp hpx).resolve_left (hψx.trans_ne hgnz)
    rw [hAbs, hKzero] at hlex
    exact abs_eq_zero.mp (le_antisymm hlex (abs_nonneg _))
  refine ⟨ψ, ?_, ?_⟩
  · have hae : ∀ᵐ x ∂μ, x ∉ E := (compl_mem_ae_iff.mpr hEzero : Eᶜ ∈ ae μ)
    filter_upwards [hψ, hψg, hae] with x hx hxg hxE
    exact lt_of_le_of_ne hx ((hxg.trans_ne hxE).symm)
  · intro φ
    rw [← hF (K φ), ← hF φ]
    exact hEig φ

end WantedExt.Biology.StrictlyPositiveEigenfunctionalWanted
