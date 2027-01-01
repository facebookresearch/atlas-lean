/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothSimplexFacePullback
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration along slices of the parameter simplex

Each nonempty coordinate slice starts at the corresponding coordinate face and ends
on the slanted face. The upper parametrizations have the same integral because
the affine transition preserves the full parameter simplex.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels

open MeasureTheory Set
open scoped ContDiff

variable {p : ℕ}

local notation "E" => SimplexCoordinates
local notation "D" => standardParameterDomain

/-- For an arbitrary real integrand on the ambient space, the upper endpoint in coordinate
`i` gives the same integral over the parameter simplex as the zeroth face map.
The change of variables uses `integral_image_eq_integral_abs_det_fderiv_smul`. -/
theorem integral_upperParameter (i : Fin (p + 1)) (g : E (p + 1) → ℝ) :
    (∫ y in D p, g (upperParameter i y)) = ∫ y in D p, g (parameterFace 0 y) := by
  let f := dropParameter i ∘ upperParameter (0 : Fin (p + 1))
  let L := (dropParameter i).comp (faceLinear 0)
  have hd (x : E p) : HasFDerivAt f L x :=
    (dropParameter i).hasFDerivAt.comp x (hasFDerivAt_parameterFace 0 x)
  have hb : BijOn f (D p) (D p) := upperParameter_bijOn i 0
  have hc := isCompact_standardParameterDomain p
  have changeVar (h : E p → ℝ) :
      (∫ y in D p, h y) = |L.det| * ∫ y in D p, h (f y) := by
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume (f' := fun _ => L)
      hc.measurableSet (fun x _ => (hd x).hasFDerivWithinAt) hb.injOn h
    rw [hb.image_eq, integral_smul, smul_eq_mul] at hcv
    exact hcv
  have hpos : 0 < volume.real (D p) := by
    exact ENNReal.toReal_pos (ne_of_gt
      ((isOpen_interior.measure_pos volume (interior_standardParameterDomain_nonempty p)).trans_le
        (measure_mono interior_subset))) hc.measure_lt_top.ne
  have hone : |L.det| = 1 := by
    have he := changeVar (fun _ => 1)
    simp only [setIntegral_const, smul_eq_mul, mul_one] at he
    exact mul_right_cancel₀ hpos.ne' (he.symm.trans (one_mul _).symm)
  rw [changeVar (fun y => g (upperParameter i y)), hone, one_mul]
  simp only [f, Function.comp_apply, upperParameter_dropParameter i (sum_upperParameter 0 _)]
  rfl

private theorem integral_slices (i : Fin (p + 1)) (g : E (p + 1) → ℝ)
    (hg : IntegrableOn g (D (p + 1))) :
    (∫ x in D (p + 1), g x) =
      ∫ y in D p, ∫ t in Icc 0 (1 - ∑ j, y j), g (insertParameter i y t) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (p + 1) → ℝ))
  have he : MeasurePreserving e := (PiLp.volume_preserving_toLp (Fin (p + 1))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) i).symm
  have hD := (isCompact_standardParameterDomain (p + 1)).measurableSet
  have hd := (isCompact_standardParameterDomain p).measurableSet
  let G := (D (p + 1)).indicator g
  have hG : Integrable (G ∘ e) (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).2 (hg.integrable_indicator hD)
  have ht : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin p → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin p)
  rw [← integral_indicator hD, ← he.integral_comp e.measurableEmbedding]
  change (∫ z, (G ∘ e) z ∂volume.prod volume) = _
  rw [integral_prod_symm (G ∘ e) hG, ← integral_indicator hd,
    ← ht.integral_comp (MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  let y : E p := WithLp.toLp 2 z
  change (∫ t, G (insertParameter i y t)) =
    (D p).indicator (fun y => ∫ t in Icc 0 (1 - ∑ j, y j), g (insertParameter i y t)) y
  by_cases hy : y ∈ D p
  · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with t
    simp [G, indicator, insertParameter_mem, hy]
  · simp [G, indicator, insertParameter_mem, hy]

/-- For a real function differentiable with continuous first derivative at each point of the
closed parameter simplex, integrate one partial derivative along its coordinate slices.
The upper and lower integrals use the native parameter face order. -/
theorem integral_parameter_partial (i : Fin (p + 1)) (g : E (p + 1) → ℝ)
    (hg : ∀ x ∈ D (p + 1), ContDiffAt ℝ 1 g x) :
    (∫ x in D (p + 1), fderiv ℝ g x (EuclideanSpace.single i 1)) =
      (∫ y in D p, g (parameterFace 0 y)) - ∫ y in D p, g (parameterFace i.succ y) := by
  let dg := fun x => fderiv ℝ g x (EuclideanSpace.single i 1)
  have hc : ContinuousOn dg (D (p + 1)) := by
    intro x hx
    exact (((hg x hx).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hu : Continuous (upperParameter i) := by
    unfold upperParameter insertParameter
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    cases j using Fin.succAboveCases i with
    | x =>
      simp only [Fin.insertNth_apply_same]
      exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
        (EuclideanSpace.proj j).continuous)
    | p j =>
      simp only [Fin.insertNth_apply_succAbove]
      exact (EuclideanSpace.proj j).continuous
  have hl : Continuous (parameterFace i.succ) :=
    continuous_iff_continuousAt.2 fun y => (hasFDerivAt_parameterFace i.succ y).continuousAt
  have hg' : ContinuousOn g (D (p + 1)) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hgu : IntegrableOn (fun y => g (upperParameter i y)) (D p) :=
    (hg'.comp hu.continuousOn (fun _ hy => upperParameter_mem i hy)).integrableOn_compact
      (isCompact_standardParameterDomain p)
  have hgl : IntegrableOn (fun y => g (parameterFace i.succ y)) (D p) :=
    (hg'.comp hl.continuousOn (fun _ hy => parameterFace_mem i.succ hy)).integrableOn_compact
      (isCompact_standardParameterDomain p)
  change (∫ x in D (p + 1), dg x) = _
  rw [← integral_upperParameter i, ← integral_sub hgu hgl,
    integral_slices i dg (hc.integrableOn_compact (isCompact_standardParameterDomain _))]
  refine setIntegral_congr_fun (isCompact_standardParameterDomain p).measurableSet ?_
  intro y hy
  let a := 1 - ∑ j, y j
  have ha : 0 ≤ a := sub_nonneg.mpr hy.2
  have line (t : ℝ) : HasDerivAt (insertParameter i y) (EuclideanSpace.single i 1) t := by
    have h : insertParameter i y =
        fun s => s • (EuclideanSpace.single i (1 : ℝ)) + insertParameter i y 0 := by
      funext s
      refine PiLp.ext fun j => ?_
      cases j using Fin.succAboveCases i with
      | x => simp [insertParameter, EuclideanSpace.single]
      | p j =>
        simp [insertParameter, EuclideanSpace.single, Fin.succAbove_ne]
    rw [h]
    simpa using ((hasDerivAt_id' t).smul_const (EuclideanSpace.single i (1 : ℝ))).add_const
      (insertParameter i y 0)
  have hm : MapsTo (insertParameter i y) (Icc 0 a) (D (p + 1)) :=
    fun t ht => (insertParameter_mem i y t).2 ⟨hy, ht⟩
  change (∫ t in Icc 0 a, dg (insertParameter i y t)) =
    (g ∘ insertParameter i y) a - (g ∘ insertParameter i y) 0
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le ha]
    intro t ht
    exact ((hg _ (hm ht)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (line t)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact hc.comp (fun t _ =>
      (line t).continuousAt.continuousWithinAt) hm

end MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
