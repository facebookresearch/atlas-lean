/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannDensity
import MathlibExt.Probability.Distributions.GaussianL2Limit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Interpolation at small scales on a smooth bounded domain in three dimensions

On a patch admitting inward translations, compare a smooth function with its translates
by integrating its gradient on segments. Averaging over a ball of directions controls
the translated term by the square of the L¹ norm divided by the cube of the scale.
A finite cover and smooth approximation extend the estimate to L² functions with L²
weak first derivatives.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder.IsSmoothBoundedDomain

local notation "X" => E 3

variable {U W : Set X} {u : X → ℝ} {δ : ℝ}

private noncomputable def density (u : X → ℝ) (z : X) : ℝ :=
  ∑ i, partialDeriv i u z ^ 2

private theorem directional_le (u : X → ℝ) (z v : X) :
    (fderiv ℝ u z v) ^ 2 ≤ ‖v‖ ^ 2 * density u z := by
  have he : ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    ext j
    simp [Pi.single_apply]
  have he' : fderiv ℝ u z v = ∑ i, v i * partialDeriv i u z := by
    conv_lhs => rw [← he, map_sum]
    simp [map_smul, partialDeriv]
  rw [he', EuclideanSpace.norm_sq_eq, density]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem segment_bound (hu : ContDiff ℝ ∞ u) (hd : 0 < δ) (x v : X) :
    u x ^ 2 ≤ 2 * (|u x| * |u (x + δ • v)|) +
      δ * ‖v‖ ^ 2 * ∫ t in Ioc 0 δ, density u (x + t • v) := by
  let D (t : ℝ) := fderiv ℝ u (x + t • v) v
  have hc := hu.continuous_fderiv (by simp)
  have hD : Continuous D := hc.comp (by fun_prop : Continuous fun t : ℝ => x + t • v)
    |>.clm_apply continuous_const
  have hE : Continuous (density u) := by unfold density partialDeriv; fun_prop
  have hft : (∫ t in Ioc 0 δ, D t) = u (x + δ • v) - u x := by
    rw [← intervalIntegral.integral_of_le hd.le]
    have hf (t : ℝ) : HasDerivAt (fun r : ℝ => u (x + r • v)) (D t) t := by
      have h : HasDerivAt (fun r : ℝ => x + r • v) v t := by
        simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
      exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (hD.intervalIntegrable 0 δ)
  have hi : IntegrableOn (fun t : ℝ => density u (x + t • v)) (Ioc 0 δ) :=
    (hE.comp (by fun_prop : Continuous fun t : ℝ => x + t • v)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have h := setIntegral_mono_on
    ((hD.integrableOn_Icc.mono_set (Ioc_subset_Icc_self (a := 0) (b := δ))).const_mul
      (-2 * u x)) ((integrableOn_const (measure_Ioc_lt_top.ne) (C := u x ^ 2 / δ)).add
        (hi.const_mul (δ * ‖v‖ ^ 2))) measurableSet_Ioc
    (fun t _ => show -2 * u x * D t ≤ u x ^ 2 / δ + δ * ‖v‖ ^ 2 * density u (x + t • v) by
      have hdir : D t ^ 2 ≤ ‖v‖ ^ 2 * density u (x + t • v) := directional_le _ _ _
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hdir (sq_nonneg δ), sq_nonneg (u x + δ * D t)])
  simp only [Pi.add_apply, integral_const_mul, hft] at h
  rw [integral_add (integrable_const _) (hi.const_mul _), setIntegral_const,
    Real.volume_real_Ioc_of_le hd.le, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hd.ne',
    integral_const_mul] at h
  linarith only [h, (le_abs_self (u x * u (x + δ • v))).trans_eq (abs_mul _ _)]

private theorem affine_integral_le {f : X → ℝ} (hU : IsSmoothBoundedDomain U)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hd : 0 < δ) (hW : MeasurableSet W) (z : X)
    (hin : ∀ v ∈ W, z + δ • v ∈ U) :
    (∫ v in W, f (z + δ • v)) ≤ (δ ^ 3)⁻¹ * ∫ x in U, f x := by
  let g := U.indicator f
  have hg : Integrable g := (integrable_indicator_iff hU.isOpen.measurableSet).mpr
    ((hf.continuousOn.integrableOn_compact hU.isBounded.isCompact_closure).mono_set subset_closure)
  have hi : Integrable (fun v => g (z + δ • v)) :=
    (integrable_comp_smul_iff volume (fun a => g (z + a)) hd.ne').mpr
      (((measurePreserving_add_left volume z).integrable_comp hg.1).mpr hg)
  calc
    _ = ∫ v in W, g (z + δ • v) := setIntegral_congr_fun hW fun v hv =>
      (indicator_of_mem (hin v hv) f).symm
    _ ≤ ∫ v, g (z + δ • v) := setIntegral_le_integral hi
      (.of_forall fun _ => indicator_nonneg (fun x _ => hn x) _)
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun a => g (z + a)) δ (hR := hd.le),
        integral_add_left_eq_self, smul_eq_mul, finrank_euclideanSpace_fin, integral_indicator
          hU.isOpen.measurableSet]

private theorem patch_direction (hU : IsSmoothBoundedDomain U) (hu : ContDiff ℝ ∞ u)
    (hd : 0 < δ) (hW : MeasurableSet W) (hw : W ⊆ U) (v : X)
    (hin : ∀ x ∈ W, ∀ t ∈ Ioc 0 δ, x + t • v ∈ U) :
    (∫ x in W, u x ^ 2) ≤ 2 * (∫ x in W, |u x| * |u (x + δ • v)|) +
      δ ^ 2 * ‖v‖ ^ 2 * ∫ x in U, density u x := by
  have hb := hU.isBounded.subset hw
  have hc := hu.continuous_fderiv (by simp)
  have hE : Continuous (density u) := by unfold density partialDeriv; fun_prop
  let F (x : X) (t : ℝ) := density u (x + t • v)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict W).prod (volume.restrict (Ioc 0 δ))) := by
    rw [Measure.prod_restrict]
    have hF : Continuous (Function.uncurry F) :=
      hE.comp (by fun_prop : Continuous fun p : X × ℝ => p.1 + p.2 • v)
    exact (hF.continuousOn.integrableOn_compact
      (hb.prod (isBounded_Ioc (0 : ℝ) δ)).isCompact_closure).mono_set
      subset_closure
  have he : (∫ x in W, ∫ t in Ioc 0 δ, F x t) ≤ δ * ∫ x in U, density u x := by
    rw [integral_integral_swap hi]
    have H : ∀ t ∈ Ioc 0 δ, (∫ x in W, F x t) ≤ ∫ x in U, density u x := by
      intro t ht
      have ha := affine_integral_le hU hE (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        one_pos hW (t • v) (fun x hx => by simpa [add_comm] using hin x hx t ht)
      simpa [F, add_comm] using ha
    simpa only [setIntegral_const, Real.volume_real_Ioc_of_le hd.le, sub_zero, smul_eq_mul]
      using! setIntegral_mono_on hi.integral_prod_right (integrable_const _) measurableSet_Ioc H
  have hc' := hu.continuous
  have hx {f : X → ℝ} (h : Continuous f) : IntegrableOn f W :=
    (h.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hp : IntegrableOn (fun x => |u x| * |u (x + δ • v)|) W := hx (by fun_prop)
  have h := setIntegral_mono_on (hx (hc'.pow 2))
    ((hp.const_mul 2).add (hi.integral_prod_left.const_mul (δ * ‖v‖ ^ 2))) hW
    (fun x _ => segment_bound hu hd x v)
  simp only [Pi.add_apply] at h
  rw [integral_add (hp.const_mul 2) (hi.integral_prod_left.const_mul _), integral_const_mul,
    integral_const_mul] at h
  exact h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ δ * ‖v‖ ^ 2)).trans_eq (by ring)))

private theorem patch_bound (hU : IsSmoothBoundedDomain U) (hu : ContDiff ℝ ∞ u)
    (hd : 0 < δ) (hW : MeasurableSet W) (hw : W ⊆ U) (w : X)
    (hin : ∀ x ∈ W, ∀ t ∈ Ioc 0 δ, ∀ v ∈ closedBall w 1, x + t • v ∈ U) :
    (∫ x in W, u x ^ 2) ≤ δ ^ 2 * (‖w‖ + 1) ^ 2 * (∫ x in U, density u x) +
      2 / volume.real (closedBall w 1) * (∫ x in U, |u x|) ^ 2 / δ ^ 3 := by
  let A := closedBall w 1
  have hA : MeasurableSet A := measurableSet_closedBall
  have ha := isCompact_closedBall w (1 : ℝ)
  have hv : 0 < volume.real A :=
    ENNReal.toReal_pos (ne_of_gt (measure_closedBall_pos volume w one_pos))
      ha.measure_lt_top.ne
  have hc := hu.continuous
  let F (v x : X) := |u x| * |u (x + δ • v)|
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict A).prod (volume.restrict W)) := by
    rw [Measure.prod_restrict]
    have hF : Continuous (Function.uncurry F) := by
      change Continuous (fun p : X × X => |u p.2| * |u (p.2 + δ • p.1)|)
      fun_prop
    exact (hF.continuousOn.integrableOn_compact
      (ha.isBounded.prod (hU.isBounded.subset hw)).isCompact_closure).mono_set subset_closure
  let M := ∫ x in U, |u x|
  have hmass : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hM : IntegrableOn (fun x => |u x|) U :=
    (hc.abs.continuousOn.integrableOn_compact hU.isBounded.isCompact_closure).mono_set
      subset_closure
  have hf : (∫ v in A, ∫ x in W, F v x) ≤ M ^ 2 / δ ^ 3 := by
    rw [integral_integral_swap hi]
    have H : ∀ x ∈ W, (∫ v in A, F v x) ≤ |u x| * ((δ ^ 3)⁻¹ * M) := by
      intro x hx
      unfold F
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (affine_integral_le hU hc.abs (fun _ => abs_nonneg _)
        hd hA x (hin x hx δ ⟨hd, le_rfl⟩)) (abs_nonneg _)
    have ht := setIntegral_mono_on hi.integral_prod_right
      ((hM.mono_set hw).mul_const _) hW H
    rw [integral_mul_const] at ht
    have hh : (∫ x in W, |u x|) ≤ M := setIntegral_mono_set hM
      (.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hw)
    exact ht.trans ((mul_le_mul_of_nonneg_right hh (by positivity :
      0 ≤ (δ ^ 3)⁻¹ * M)).trans_eq (by ring))
  let D := δ ^ 2 * (‖w‖ + 1) ^ 2 * ∫ x in U, density u x
  have H : ∀ v ∈ A, (∫ x in W, u x ^ 2) ≤ 2 * (∫ x in W, F v x) + D := by
    intro v hv'
    have hn : ‖v‖ ≤ ‖w‖ + 1 := by
      have := norm_le_norm_sub_add v w
      rw [← dist_eq_norm] at this
      linarith [mem_closedBall.mp hv']
    have he : 0 ≤ ∫ x in U, density u x :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (patch_direction hU hu hd hW hw v (fun x hx t ht => hin x hx t ht v hv')).trans
      (add_le_add le_rfl (by unfold D; gcongr))
  have h := setIntegral_mono_on (integrableOn_const ha.measure_lt_top.ne)
    ((hi.integral_prod_left.const_mul 2).add (integrableOn_const ha.measure_lt_top.ne)) hA H
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.integral_prod_left.const_mul _) (integrableOn_const ha.measure_lt_top.ne),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, integral_const_mul] at h
  change _ ≤ D + 2 / volume.real A * M ^ 2 / δ ^ 3
  apply le_of_mul_le_mul_left _ hv
  rw [mul_add, show volume.real A * (2 / volume.real A * M ^ 2 / δ ^ 3) =
    2 * (M ^ 2 / δ ^ 3) by field_simp]
  rw [add_comm]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)

private theorem smooth_bound (hU : IsSmoothBoundedDomain U) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ δ ∈ Ioc (0 : ℝ) r, ∀ u : X → ℝ, ContDiff ℝ ∞ u →
      (∫ x in U, u x ^ 2) ≤ C * (δ ^ 2 * (∑ i, ∫ x in U, partialDeriv i u x ^ 2) +
        (∫ x in U, |u x|) ^ 2 / δ ^ 3) := by
  obtain ⟨ι, _, W, w, r, _, hr, ho, hcov, _, _, _, hin⟩ := hU.exists_inward_cover
  let a (i : ι) := (‖w i‖ + 1) ^ 2
  let b (i : ι) := 2 / volume.real (closedBall (w i) 1)
  have ha (i) : 0 ≤ a i := sq_nonneg _
  have hb (i) : 0 ≤ b i := div_nonneg (by norm_num) measureReal_nonneg
  refine ⟨1 + ∑ i, (a i + b i), r, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => add_nonneg (ha i) (hb i)), hr, ?_⟩
  rintro δ ⟨hd, hδ⟩ u hu
  have hI {f : X → ℝ} (hf : Continuous f) : IntegrableOn f U :=
    (hf.continuousOn.integrableOn_compact hU.isBounded.isCompact_closure).mono_set subset_closure
  have hm (i) := (ho i).measurableSet
  have huI : IntegrableOn (fun x => u x ^ 2) U := hI (hu.continuous.pow 2)
  have hD : (∫ x in U, density u x) = ∑ i, ∫ x in U, partialDeriv i u x ^ 2 := by
    have hc := hu.continuous_fderiv (by simp)
    exact integral_finsetSum _ (fun i _ => hI (by unfold partialDeriv; fun_prop))
  rw [← hD]
  let d := δ ^ 2 * ∫ x in U, density u x
  let m := (∫ x in U, |u x|) ^ 2 / δ ^ 3
  have hd' : 0 ≤ d := mul_nonneg (sq_nonneg _) (integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hm' : 0 ≤ m := div_nonneg (sq_nonneg _) (by positivity)
  let F (i : ι) := (W i).indicator (fun x => u x ^ 2)
  have hi (i) (_ : i ∈ Finset.univ) : IntegrableOn (F i) U := huI.indicator (hm i)
  calc
    _ ≤ ∫ x in U, ∑ i, F i x := by
      apply setIntegral_mono_on huI (integrable_finsetSum _ hi) hU.isOpen.measurableSet
      intro x hx
      obtain ⟨i, hx'⟩ := mem_iUnion.mp (hcov (subset_closure hx))
      exact (indicator_of_mem hx' (fun x => u x ^ 2)).symm.le.trans (Finset.single_le_sum
        (f := fun i => F i x) (fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _)
        (Finset.mem_univ i))
    _ ≤ ∑ i, (a i + b i) * (d + m) := by
      rw [integral_finsetSum _ hi]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold F
      rw [setIntegral_indicator (hm i), inter_comm]
      have hp := patch_bound hU hu hd ((hm i).inter hU.isOpen.measurableSet)
        inter_subset_right (w i) (fun x hx t ht => hin i x hx t ⟨ht.1, ht.2.trans hδ⟩)
      refine hp.trans (le_trans (b := a i * d + b i * m) ?_ ?_)
      · unfold a b d m
        exact le_of_eq (by ring)
      · nlinarith only [mul_nonneg (ha i) hm', mul_nonneg (hb i) hd']
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (add_nonneg hd' hm')

/-- On a smooth bounded domain in three dimensions, for all sufficiently small positive
scales `δ`, the squared L² norm of any L² function with L² weak first partials is bounded
by a fixed constant times the sum of `δ²` times the gradient energy and `δ⁻³` times the
squared L¹ norm. The constant and the range of scales depend only on the domain. -/
public theorem exists_interpolation_bound (hU : IsSmoothBoundedDomain U) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ δ ∈ Ioc (0 : ℝ) r, ∀ (u : X → ℝ) (G : Fin 3 → X → ℝ),
      MemLp u 2 (volume.restrict U) →
      (∀ i, MemLp (G i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (G i)) →
      (∫ x in U, u x ^ 2) ≤ C * (δ ^ 2 * (∑ i, ∫ x in U, G i x ^ 2) +
        (∫ x in U, |u x|) ^ 2 / δ ^ 3) := by
  obtain ⟨C, r, hC, hr, h⟩ := smooth_bound hU
  refine ⟨C, r, hC, hr, ?_⟩
  intro δ hδ u G hu hG
  let : IsFiniteMeasure ((volume : Measure X).restrict U) :=
    isFiniteMeasure_restrict.mpr hU.isBounded.measure_lt_top.ne
  obtain ⟨f, hf, hv, hg⟩ := hU.exists_smooth_approximation hu hG
  have hL (k) : MemLp (f k) 2 (volume.restrict U) :=
    (hf k).1.continuous.memLp_of_hasCompactSupport (hf k).2.1
  have hD (i k) : MemLp (partialDeriv i (f k)) 2 (volume.restrict U) :=
    (((hf k).1.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).memLp_of_hasCompactSupport
      (((hf k).2.1.fderiv ℝ).comp_left
        (g := fun L : X →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl)
  have hs {v : X → ℝ} {g : ℕ → X → ℝ} (h₁ : MemLp v 2 (volume.restrict U))
      (h₂ : ∀ k, MemLp (g k) 2 (volume.restrict U))
      (h₃ : Tendsto (fun k => eLpNorm (g k - v) 2 (volume.restrict U)) atTop (𝓝 0)) :
      Tendsto (fun k => ∫ x in U, g k x ^ 2) atTop (𝓝 (∫ x in U, v x ^ 2)) := by
    simpa only [sq] using
      ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm h₂ h₂ h₁ h₁ h₃ h₃
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hs (hG i).1 (hD i) (hg i))
  have ha : Tendsto (fun k => eLpNorm (|f k| - |u|)
      2 (volume.restrict U)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun k => bot_le) (fun k => ?_)
    apply eLpNorm_mono ((hL k).abs.sub hu.abs).aestronglyMeasurable
    intro x
    simp only [Pi.sub_apply, Pi.abs_apply, Real.norm_eq_abs]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have ho : MemLp (fun _ : X => (1 : ℝ)) 2 (volume.restrict U) := memLp_const _
  have hm' : Tendsto (fun k => ∫ x in U, |f k x|) atTop (𝓝 (∫ x in U, |u x|)) := by
    simpa only [Pi.abs_apply, mul_one] using
      ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm
        (fun k => (hL k).abs) (fun _ => ho) hu.abs ho ha (by simp)
  have hm := (hm'.pow 2).div_const (δ ^ 3)
  exact le_of_tendsto_of_tendsto' (hs hu hL hv)
    (((ht.const_mul (δ ^ 2)).add hm).const_mul C) fun k => h δ hδ (f k) (hf k).1

end MathlibExt.Analysis.PDE.NeumannCylinder.IsSmoothBoundedDomain
