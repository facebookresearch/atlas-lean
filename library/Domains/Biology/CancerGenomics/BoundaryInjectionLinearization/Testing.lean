/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-!
# Testing the shifted path equation

Multipliers act on product `L²` classes. A time test times the integrating factor
is a terminal primitive; the derivative of the factor cancels the shift in the form.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (IsTimeTest)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

noncomputable section

variable {n : ℕ} {ν : Measure (ℝ × E n)} {T l : ℝ} {θ : ℝ → ℝ}

/-- Multiplication on the cylinder by an essentially bounded real coefficient, via
`ContinuousLinearMap.holderL`. -/
public def weight {a : ℝ × E n → ℝ} (ha : MemLp a ⊤ ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  ContinuousLinearMap.holderL ν ⊤ 2 2 (ContinuousLinearMap.mul ℝ ℝ) (ha.toLp a)

/-- By `ContinuousLinearMap.coeFn_holder`, the action of an essentially bounded cylinder
coefficient is pointwise almost everywhere. -/
public theorem weight_ae {a : ℝ × E n → ℝ} (ha : MemLp a ⊤ ν) (x : Lp ℝ 2 ν) :
    ⇑(weight ha x) =ᵐ[ν] fun z => a z * x z := by
  refine (ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℝ ℝ)
    (ha.toLp a) x).trans ?_
  filter_upwards [ha.coeFn_toLp] with z hz
  rw [hz]; rfl

/-- A pointwise lower bound almost everywhere for the essentially bounded diffusion is
also a lower bound in quadratic form on the cylinder. -/
public theorem weight_lower {a : ℝ × E n → ℝ} (ha : MemLp a ⊤ ν) {δ : ℝ}
    (hd : ∀ᵐ z ∂ν, δ ≤ a z) (x : Lp ℝ 2 ν) : δ * ‖x‖ ^ 2 ≤ ⟪weight ha x, x⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) x x).const_mul _)
    (L2.integrable_inner _ _) ?_
  filter_upwards [hd, weight_ae ha x] with z hz he
  simp only [he, Real.inner_apply]
  exact (mul_le_mul_of_nonneg_right hz (mul_self_nonneg _)).trans_eq (by ring)

/-- A continuous path on the real line is essentially bounded on the finite time interval. -/
public theorem time_bound {Y : Type} [NormedAddCommGroup Y] {f : ℝ → Y} (hf : Continuous f)
    (T : ℝ) : MemLp f ⊤ (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  refine memLp_top_of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC _ (Ioo_subset_Icc_self ht)

/-- Multiplying a time test by `exp (l t)` gives the terminal integral of the negative
weighted derivative on `(0,T)`. Both weighted functions are continuous on the line. -/
public theorem weighted_test (hθ : IsTimeTest T θ) (l : ℝ) :
    let φ := fun t => Real.exp (l * t) * θ t
    let ψ := fun t => -(Real.exp (l * t) * (deriv θ t + l * θ t))
    Continuous φ ∧ Continuous ψ ∧ ∀ s ∈ Ioo 0 T,
      (∫ t in Ioi s, ψ t ∂volume.restrict (Ioo 0 T)) = φ s := by
  intro φ ψ
  have h := hθ.1.continuous
  have h' := hθ.1.continuous_deriv (by simp)
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  refine ⟨by unfold φ; fun_prop, hψ, fun s hs => ?_⟩
  have hd (t : ℝ) : HasDerivAt (fun r => -φ r) (ψ t) t := by
    convert ((((hasDerivAt_id' t).const_mul l).exp).mul
      ((hθ.1.differentiable (by simp)) t).hasDerivAt).neg using 1
    unfold ψ
    ring
  rw [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioo, max_eq_left hs.1.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hψ.intervalIntegrable _ _)]
  have hz : θ T = 0 := image_eq_zero_of_notMem_tsupport fun ht => lt_irrefl _ (hθ.2.2 ht).2
  simp [φ, hz]

/-- For a time test `θ`, real `l` and a fixed vector `w` in a real Hilbert space, there
are square-integrable paths `z` and `Z` on `(0,T)` representing the negative derivative of
`exp (l t) θ(t) w` and the weighted test itself. Almost everywhere, `Z` is the terminal
primitive of `z`. -/
public theorem test_pair {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (w : W) (hθ : IsTimeTest T θ) (l : ℝ) :
    ∃ z Z : Lp W 2 (volume.restrict (Ioo 0 T)),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), z t = -(Real.exp (l * t) * (deriv θ t + l * θ t)) • w) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), Z t = (Real.exp (l * t) * θ t) • w) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), Z t = ∫ s in Ioi t, z s ∂volume.restrict (Ioo 0 T) := by
  obtain ⟨hφ, hψ, he⟩ := weighted_test hθ l
  let φ := fun t => Real.exp (l * t) * θ t
  let ψ := fun t => -(Real.exp (l * t) * (deriv θ t + l * θ t))
  let μ := volume.restrict (Ioo 0 T)
  have hm : MemLp (fun t => φ t • w) 2 μ :=
    (time_bound (hφ.smul continuous_const) T).mono_exponent le_top
  have hm' : MemLp (fun t => ψ t • w) 2 μ :=
    (time_bound (hψ.smul continuous_const) T).mono_exponent le_top
  refine ⟨hm'.toLp _, hm.toLp _, hm'.coeFn_toLp, hm.coeFn_toLp, ?_⟩
  filter_upwards [hm.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  rw [ht, integral_congr_ae (ae_restrict_of_ae hm'.coeFn_toLp), integral_smul_const, he t ht']

end

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
