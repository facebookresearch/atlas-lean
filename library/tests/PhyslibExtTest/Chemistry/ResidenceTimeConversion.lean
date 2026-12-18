/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.ResidenceTimeConversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for conversion from a residence-time distribution

Concrete instances of `MathlibExt.Chemistry.residenceTimeConversion_segregation`: the
non-constant batch conversion `X_b t = t` on the uniform residence-time law on `[0, 1]`, which
has no atoms; first-order loss at rate one half on the Dirac law at age two, for a batch
conversion known only through the batch equation; rate zero on the Dirac law at age one; a
two-atom mixture law; and a two-point convex mixture.

## Main results

- `PhyslibExtTest.Chemistry.ResidenceTimeConversion.conversion_uniform_id`: on the uniform
  law on `[0, 1]` with `X_b t = t`, the outlet conversion is the mean residence time `1 / 2`.
- `PhyslibExtTest.Chemistry.ResidenceTimeConversion.firstOrder_dirac_two`: first-order loss
  at rate one half, for an unspecified `X_b` satisfying the batch equation, gives conversion
  `1 - exp (-1)`.
- `PhyslibExtTest.Chemistry.ResidenceTimeConversion.zeroRate_dirac_one`: at rate zero the
  outlet conversion is zero.
- `PhyslibExtTest.Chemistry.ResidenceTimeConversion.firstOrder_twoAtom`: first-order loss
  at rate one on the two-atom law gives conversion one minus the mean exponential.
- `PhyslibExtTest.Chemistry.ResidenceTimeConversion.mixing_twoPoint`: mixing two
  concentrations at age one commutes with first-order evolution to age three.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators NNReal ENNReal

namespace PhyslibExtTest.Chemistry.ResidenceTimeConversion

/-- The uniform residence-time law on `[0, 1]`. -/
private noncomputable def unifLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unifLaw :=
  ⟨by rw [unifLaw, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- On the uniform residence-time law on `[0, 1]`, which has no atoms, the non-constant batch
conversion `X_b t = t` gives the outlet conversion `∫ t ∂P`, the mean residence time `1 / 2`,
from the main clause. -/
theorem conversion_uniform_id (c_out X_out : ℝ)
    (hseg : c_out = ∫ t in Ici (0 : ℝ), 2 * (1 - t) ∂unifLaw)
    (hconv : X_out = 1 - c_out / 2) :
    X_out = (∫ t in Ici (0 : ℝ), t ∂unifLaw) ∧ X_out = 1 / 2 := by
  have hP_nonneg : ∀ᵐ t ∂unifLaw, 0 ≤ t := by
    rw [unifLaw, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht => ht.1
  have hX : ∀ᵐ t ∂unifLaw, (fun t : ℝ => t) t ∈ Icc (0 : ℝ) 1 := by
    rw [unifLaw, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht => ht
  obtain ⟨hmain, -⟩ := MathlibExt.Chemistry.residenceTimeConversion_segregation
    unifLaw hP_nonneg 2 c_out X_out (by norm_num) (fun t => t)
    measurable_id.aemeasurable hX hseg hconv
  have hcalc : (∫ t in Ici (0 : ℝ), t ∂unifLaw) = 1 / 2 := by
    rw [unifLaw, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_right.mpr Icc_subset_Ici_self, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  exact ⟨hmain, hmain.trans hcalc⟩

/-- First-order loss at rate one half on the Dirac residence-time law at age two, for a batch
conversion `X_b` known only through the batch equation `c_b = c₀ (1 - X_b)`: the first-order
clause gives the outlet conversion `1 - exp (-1)`. The hypotheses hold for
`X_b t = 1 - exp (-t / 2)`. -/
theorem firstOrder_dirac_two (X_b : ℝ → ℝ) (hX_meas : AEMeasurable X_b (Measure.dirac 2))
    (hX : ∀ᵐ t ∂(Measure.dirac (2 : ℝ)), X_b t ∈ Icc (0 : ℝ) 1)
    (hbatch : ∀ᵐ t ∂(Measure.dirac (2 : ℝ)),
      Chemistry.Kinetics.firstOrderSol 2 (1 / 2) t = 2 * (1 - X_b t))
    (c_out X_out : ℝ)
    (hseg : c_out = ∫ t in Ici (0 : ℝ), 2 * (1 - X_b t) ∂(Measure.dirac 2))
    (hconv : X_out = 1 - c_out / 2) :
    X_out = 1 - Real.exp (-1) := by
  have hm2 : (2 : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (by norm_num)
  have hP_nonneg : ∀ᵐ t ∂(Measure.dirac (2 : ℝ)), 0 ≤ t := by
    rw [ae_dirac_iff measurableSet_Ici]
    norm_num
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (Chemistry.Kinetics.firstOrderSol 2 (1 / 2))
        (-(1 / 2) * Chemistry.Kinetics.firstOrderSol 2 (1 / 2) t) t :=
    fun t _ => Chemistry.Kinetics.hasDerivAt_firstOrderSol 2 (1 / 2) t
  have hc_b0 : Chemistry.Kinetics.firstOrderSol 2 (1 / 2) 0 = 2 :=
    Chemistry.Kinetics.firstOrderSol_zero 2 (1 / 2)
  obtain ⟨-, hrest⟩ := MathlibExt.Chemistry.residenceTimeConversion_segregation
    (Measure.dirac 2) hP_nonneg 2 c_out X_out (by norm_num) X_b hX_meas hX hseg hconv
  obtain ⟨hfo_all, -⟩ := hrest (1 / 2) (by norm_num)
  obtain ⟨hfirst, -⟩ :=
    hfo_all (Chemistry.Kinetics.firstOrderSol 2 (1 / 2)) hderiv hc_b0 hbatch
  have hcalc : (∫ t in Ici (0 : ℝ), Real.exp (-(1 / 2) * t) ∂(Measure.dirac 2))
      = Real.exp (-1) := by
    rw [setIntegral_dirac]
    simp only [hm2, ite_true]
    congr 1
    ring
  rw [hcalc] at hfirst
  linarith

/-- At rate zero on the Dirac residence-time law at age one, the outlet conversion is zero,
from the zero-rate clause. -/
theorem zeroRate_dirac_one (c_out X_out : ℝ)
    (hseg : c_out
      = ∫ t in Ici (0 : ℝ), 2 * (1 - (fun _ : ℝ => (0 : ℝ)) t) ∂(Measure.dirac 1))
    (hconv : X_out = 1 - c_out / 2) :
    X_out = 0 := by
  have hP_nonneg : ∀ᵐ t ∂(Measure.dirac (1 : ℝ)), 0 ≤ t := by
    rw [ae_dirac_iff measurableSet_Ici]
    exact zero_le_one
  have hX : ∀ᵐ t ∂(Measure.dirac (1 : ℝ)), (fun _ : ℝ => (0 : ℝ)) t ∈ Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun _ => Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (Chemistry.Kinetics.firstOrderSol 2 0)
        (-0 * Chemistry.Kinetics.firstOrderSol 2 0 t) t :=
    fun t _ => Chemistry.Kinetics.hasDerivAt_firstOrderSol 2 0 t
  have hc_b0 : Chemistry.Kinetics.firstOrderSol 2 0 0 = 2 :=
    Chemistry.Kinetics.firstOrderSol_zero 2 0
  have hae : ∀ᵐ t ∂(Measure.dirac (1 : ℝ)),
      Chemistry.Kinetics.firstOrderSol 2 0 t = 2 * (1 - (fun _ : ℝ => (0 : ℝ)) t) :=
    Filter.Eventually.of_forall fun t => by
      simp only [Chemistry.Kinetics.firstOrderSol]
      have harg : (-0 : ℝ) * t = 0 := by ring
      rw [harg, Real.exp_zero]
      norm_num
  obtain ⟨-, hrest⟩ := MathlibExt.Chemistry.residenceTimeConversion_segregation
    (Measure.dirac 1) hP_nonneg 2 c_out X_out (by norm_num) (fun _ => (0 : ℝ))
    aemeasurable_const hX hseg hconv
  obtain ⟨hfo_all, -⟩ := hrest 0 le_rfl
  obtain ⟨-, hk0⟩ :=
    hfo_all (Chemistry.Kinetics.firstOrderSol 2 0) hderiv hc_b0 hae
  exact hk0 rfl

/-- Two-atom residence-time law with equal weights at ages one and three. -/
private noncomputable def Pmix : Measure ℝ :=
  (((1 / 2 : ℝ≥0)) : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
  (((1 / 2 : ℝ≥0)) : ℝ≥0∞) • Measure.dirac (3 : ℝ)

/-- First-order loss at rate one on the two-atom residence-time law with equal weights at
ages one and three: the outlet conversion is one minus the mean of the exponentials, from
the first-order clause. -/
theorem firstOrder_twoAtom (c_out X_out : ℝ)
    (hseg : c_out
      = ∫ t in Ici (0 : ℝ), 2 * (1 - (1 - Real.exp (-1 * t))) ∂Pmix)
    (hconv : X_out = 1 - c_out / 2) :
    X_out = 1 - (Real.exp (-1) + Real.exp (-3)) / 2 := by
  have hm1 : (1 : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr zero_le_one
  have hm3 : (3 : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (by norm_num)
  have hc_ne : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have hc_top : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by simp
  have hc_real : ((1 / 2 : ℝ≥0) : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by simp
  have hPuniv : Pmix Set.univ = 1 := by
    unfold Pmix
    simp only [add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ (1 : ℝ)),
      Measure.dirac_apply_of_mem (Set.mem_univ (3 : ℝ)), smul_eq_mul, mul_one]
    rw [← ENNReal.coe_add]
    norm_num
  have : IsProbabilityMeasure Pmix := ⟨hPuniv⟩
  have hP_nonneg : ∀ᵐ t ∂Pmix, 0 ≤ t := by
    unfold Pmix
    rw [ae_add_measure_iff]
    constructor
    · rw [Measure.ae_ennreal_smul_measure_iff hc_ne]
      rw [ae_dirac_iff measurableSet_Ici]
      exact zero_le_one
    · rw [Measure.ae_ennreal_smul_measure_iff hc_ne]
      rw [ae_dirac_iff measurableSet_Ici]
      norm_num
  have hcont : Continuous (fun t : ℝ => 1 - Real.exp (-1 * t)) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  have hmeas : MeasurableSet {x : ℝ | 1 - Real.exp (-1 * x) ∈ Icc (0 : ℝ) 1} :=
    hcont.measurable measurableSet_Icc
  have hpt1 : (1 : ℝ) - Real.exp (-1 * 1) ∈ Icc (0 : ℝ) 1 := by
    have he1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have he0 : (0 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_pos _
    have harg : (-1 : ℝ) * 1 = -1 := by ring
    rw [harg]
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hpt3 : (1 : ℝ) - Real.exp (-1 * 3) ∈ Icc (0 : ℝ) 1 := by
    have he1 : Real.exp (-3 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have he0 : (0 : ℝ) < Real.exp (-3 : ℝ) := Real.exp_pos _
    have harg : (-1 : ℝ) * 3 = -3 := by ring
    rw [harg]
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hX1 : ∀ᵐ t ∂(Measure.dirac (1 : ℝ)), 1 - Real.exp (-1 * t) ∈ Icc (0 : ℝ) 1 :=
    (ae_dirac_iff hmeas).mpr hpt1
  have hX3 : ∀ᵐ t ∂(Measure.dirac (3 : ℝ)), 1 - Real.exp (-1 * t) ∈ Icc (0 : ℝ) 1 :=
    (ae_dirac_iff hmeas).mpr hpt3
  have hX : ∀ᵐ t ∂Pmix, 1 - Real.exp (-1 * t) ∈ Icc (0 : ℝ) 1 := by
    unfold Pmix
    rw [ae_add_measure_iff]
    constructor
    · rw [Measure.ae_ennreal_smul_measure_iff hc_ne]
      exact hX1
    · rw [Measure.ae_ennreal_smul_measure_iff hc_ne]
      exact hX3
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (Chemistry.Kinetics.firstOrderSol 2 1)
        (-1 * Chemistry.Kinetics.firstOrderSol 2 1 t) t :=
    fun t _ => Chemistry.Kinetics.hasDerivAt_firstOrderSol 2 1 t
  have hc_b0 : Chemistry.Kinetics.firstOrderSol 2 1 0 = 2 :=
    Chemistry.Kinetics.firstOrderSol_zero 2 1
  have hae : ∀ᵐ t ∂Pmix,
      Chemistry.Kinetics.firstOrderSol 2 1 t = 2 * (1 - (1 - Real.exp (-1 * t))) :=
    Filter.Eventually.of_forall fun t => by
      simp only [Chemistry.Kinetics.firstOrderSol]
      ring
  obtain ⟨-, hrest⟩ := MathlibExt.Chemistry.residenceTimeConversion_segregation
    Pmix hP_nonneg 2 c_out X_out (by norm_num)
    (fun t => 1 - Real.exp (-1 * t)) hcont.aemeasurable hX hseg hconv
  obtain ⟨hfo_all, -⟩ := hrest 1 (by norm_num)
  obtain ⟨hfirst, -⟩ := hfo_all (Chemistry.Kinetics.firstOrderSol 2 1) hderiv hc_b0 hae
  have h1 : Integrable (fun t : ℝ => Real.exp (-1 * t))
      (((((1 / 2 : ℝ≥0)) : ℝ≥0∞) • Measure.dirac (1 : ℝ)).restrict (Ici (0 : ℝ))) := by
    apply Integrable.restrict
    apply Integrable.smul_measure _ hc_top
    apply integrable_dirac
    simp
  have h3 : Integrable (fun t : ℝ => Real.exp (-1 * t))
      (((((1 / 2 : ℝ≥0)) : ℝ≥0∞) • Measure.dirac (3 : ℝ)).restrict (Ici (0 : ℝ))) := by
    apply Integrable.restrict
    apply Integrable.smul_measure _ hc_top
    apply integrable_dirac
    simp
  have hPres : Pmix.restrict (Ici (0 : ℝ))
      = (((((1 / 2 : ℝ≥0)) : ℝ≥0∞) • Measure.dirac (1 : ℝ)).restrict (Ici (0 : ℝ))) +
        (((((1 / 2 : ℝ≥0)) : ℝ≥0∞) • Measure.dirac (3 : ℝ)).restrict (Ici (0 : ℝ))) := by
    unfold Pmix
    rw [Measure.restrict_add]
  have d1 : (∫ t in Ici (0 : ℝ), Real.exp (-1 * t) ∂(Measure.dirac (1 : ℝ)))
      = Real.exp (-1) := by
    rw [setIntegral_dirac]
    simp only [hm1, ite_true]
    congr 1
    ring
  have d3 : (∫ t in Ici (0 : ℝ), Real.exp (-1 * t) ∂(Measure.dirac (3 : ℝ)))
      = Real.exp (-3) := by
    rw [setIntegral_dirac]
    simp only [hm3, ite_true]
    congr 1
    ring
  have hcalc : (∫ t in Ici (0 : ℝ), Real.exp (-1 * t) ∂Pmix)
      = (Real.exp (-1) + Real.exp (-3)) / 2 := by
    rw [hPres, integral_add_measure h1 h3]
    simp only [Measure.restrict_smul, integral_smul_measure, hc_real, d1, d3]
    simp [smul_eq_mul]
    ring
  rw [hcalc] at hfirst
  linarith

/-- Mixing the concentrations one and two with weights one quarter and three quarters at
age one, then evolving at rate one half to age three, equals evolving each to age three
and then mixing. -/
theorem mixing_twoPoint :
    Chemistry.Kinetics.firstOrderSol
        (∑ (i : Fin 2), ((1 / 4 : ℝ) + (i.val : ℝ) / 2)
          * Chemistry.Kinetics.firstOrderSol ((i.val : ℝ) + 1) (1 / 2) 1)
        (1 / 2) (3 - 1)
      = ∑ (i : Fin 2), ((1 / 4 : ℝ) + (i.val : ℝ) / 2)
        * Chemistry.Kinetics.firstOrderSol ((i.val : ℝ) + 1) (1 / 2) 3 := by
  have hm1 : (1 : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr zero_le_one
  have hP_nonneg : ∀ᵐ t ∂(Measure.dirac (1 : ℝ)), 0 ≤ t := by
    rw [ae_dirac_iff measurableSet_Ici]
    exact zero_le_one
  have hX : ∀ᵐ t ∂(Measure.dirac (1 : ℝ)),
      (fun _ : ℝ => (1 / 2 : ℝ)) t ∈ Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun _ => Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have hseg : (1 : ℝ)
      = ∫ t in Ici (0 : ℝ), 2 * (1 - (fun _ : ℝ => (1 / 2 : ℝ)) t) ∂(Measure.dirac 1) := by
    rw [setIntegral_dirac]
    simp only [hm1, ite_true]
    norm_num
  have hconv : (1 / 2 : ℝ) = 1 - (1 : ℝ) / 2 := by norm_num
  obtain ⟨-, hrest⟩ := MathlibExt.Chemistry.residenceTimeConversion_segregation
    (Measure.dirac 1) hP_nonneg 2 1 (1 / 2) (by norm_num) (fun _ => (1 / 2 : ℝ))
    aemeasurable_const hX hseg hconv
  obtain ⟨-, hmix_all⟩ := hrest (1 / 2) (by norm_num)
  have hw0 : ∀ i : Fin 2, 0 ≤ (1 / 4 : ℝ) + (i.val : ℝ) / 2 := fun i => by positivity
  have hw1 : (∑ (i : Fin 2), ((1 / 4 : ℝ) + (i.val : ℝ) / 2)) = 1 := by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    norm_num
  have ha0 : ∀ i : Fin 2, 0 ≤ (i.val : ℝ) + 1 := fun i => by positivity
  exact hmix_all 2 _ _ 1 3 hw0 hw1 ha0 (by norm_num) (by norm_num)

end PhyslibExtTest.Chemistry.ResidenceTimeConversion
