/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Multipliers

/-! # Square integrability of the source terms -/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ} {d : Data n} {M A : ℝ} {φ μ σ : ℝ → E n → ℝ} {F : ℝ → ℝ}
local notation "ν" => volume.restrict d.Ω
local notation "τ" => volume.restrict (Ioo 0 d.T)
local notation "Q" => volume.restrict (SProd.sprod (Ioo 0 d.T) d.Ω)

private lemma product_bound (hφ : MemL2Q d.Ω d.T φ)
    (hM : ∀ t ∈ Icc 0 d.T, ∀ᵐ x ∂ν, |φ t x| ≤ M) :
    ∀ᵐ z ∂Q, |φ z.1 z.2| ≤ M := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm := hφ.prod.aestronglyMeasurable
  let f := hm.mk (Function.uncurry φ)
  have he : Function.uncurry φ =ᵐ[Measure.prod τ ν] f := hm.ae_eq_mk
  have hb : ∀ᵐ z ∂Measure.prod τ ν, |f z| ≤ M := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (continuous_abs.measurable.comp hm.measurable_mk) measurable_const)).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod he, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    filter_upwards [ht, hM t (Ioo_subset_Icc_self ht')] with x hx hx'
    exact (congrArg abs hx).symm.le.trans hx'
  exact (he.and hb).mono fun _ h => (congrArg abs h.1).le.trans h.2

/-- The intensity in the standing assumptions has a nonnegative common essential bound
on almost every spatial slice. -/
public lemma intensity_bound (h : StandingAssumptions d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂τ, ∀ᵐ x ∂ν, |d.c t x| ≤ C := by
  let f : ℝ × E n → ℝ := Function.uncurry d.c
  have hn : eLpNormEssSup f Q ≠ ∞ := by
    rw [← eLpNorm_exponent_top (show AEStronglyMeasurable f Q from h.c_memLp.aestronglyMeasurable)]
    exact h.c_memLp.eLpNorm_ne_top
  refine ⟨(eLpNormEssSup f Q).toReal, ENNReal.toReal_nonneg, ?_⟩
  have he : ∀ᵐ z ∂Q, |f z| ≤ (eLpNormEssSup f Q).toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f Q] with z hz
    simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono hn hz
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at he ⊢
  exact Measure.ae_ae_of_ae_prod he

private lemma bounded_comp (hφ : MemL2Q d.Ω d.T φ) (hF : Control F M A)
    (hM : ∀ t ∈ Icc 0 d.T, ∀ᵐ x ∂ν, |φ t x| ≤ M) :
    MemLp (fun z : ℝ × E n => F (φ z.1 z.2)) ∞ Q := by
  exact memLp_top_of_bound (hF.smooth.continuous.comp_aestronglyMeasurable
    (MemLp.aestronglyMeasurable hφ)) A
    ((product_bound hφ hM).mono fun _ hx => hF.value _ hx)

/-- For a square-integrable phase field bounded almost everywhere in space by `M` at
each time in `[0,T]`, the derivative of a function controlled on `[-M,M]` multiplies
any square-integrable space-time field into another square-integrable field. -/
public theorem slope_mul (hφ : MemL2Q d.Ω d.T φ) (hF : Control F M A)
    (hM : ∀ t ∈ Icc 0 d.T, ∀ᵐ x ∂ν, |φ t x| ≤ M) (hu : MemL2Q d.Ω d.T μ) :
    MemL2Q d.Ω d.T (fun t x => deriv F (φ t x) * μ t x) := by
  have hd : MemLp (fun z : ℝ × E n => deriv F (φ z.1 z.2)) ∞ Q :=
    memLp_top_of_bound ((hF.smooth.continuous_deriv (by simp)).comp_aestronglyMeasurable
      (MemLp.aestronglyMeasurable hφ)) A
      ((product_bound hφ hM).mono fun _ hx => hF.slope _ hx)
  unfold MemL2Q at hu
  exact hd.mul hu

/-- Under the standing hypotheses, suppose the three fields are square-integrable on
the cylinder, `|φ| ≤ M` almost everywhere in space at each time in `[0,T]`, and `P`, `h`,
and `F'` have `C¹` controls on `[-M,M]`. Then proliferation, treatment and `F'(φ)` are
square-integrable on the cylinder. -/
public theorem forcing_mem (h : StandingAssumptions d) (hφ : MemL2Q d.Ω d.T φ)
    (hμ : MemL2Q d.Ω d.T μ) (hσ : MemL2Q d.Ω d.T σ)
    (hM : ∀ t ∈ Icc 0 d.T, ∀ᵐ x ∂ν, |φ t x| ≤ M)
    {B C : ℝ} (hp : Control d.P M A) (hh : Control d.h M B) (hf : Control (deriv d.F) M C) :
    MemL2Q d.Ω d.T (fun t x => proliferation d (φ t x) (σ t x) (μ t x)) ∧
    MemL2Q d.Ω d.T (fun t x => d.c t x * d.h (φ t x)) ∧
    MemL2Q d.Ω d.T (fun t x => deriv d.F (φ t x)) := by
  let : IsFiniteMeasure Q := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (h.isBounded.measure_lt_top)
  have h1 : MemLp (fun _ : ℝ × E n => (1 : ℝ)) 2 Q := memLp_const _
  unfold MemL2Q at hμ hσ hφ
  have hr := (hσ.add ((h1.sub hφ).const_mul d.χ)).sub hμ
  exact ⟨(bounded_comp (d := d) hφ hp hM).mul hr, h.c_memLp.mul
    ((bounded_comp (d := d) hφ hh hM).mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)),
    (bounded_comp (d := d) hφ hf hM).mono_exponent le_top⟩

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
