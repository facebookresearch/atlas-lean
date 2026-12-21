/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

/-!
# The infinite endpoint for the unit two-sphere restriction estimate

This file defines `upperBoundInfinity` and proves `upperBoundInfinity_holds`.
A smooth parametrization on a compact rectangle gives finite surface measure.
Every source in `L∞` is then integrable, as is its Fourier phase at every ambient
point. The uniform Fourier `L¹` bound and the finite-measure `L∞` to `L¹` bound
prove the endpoint estimate.

Frozen source: Optimization Problems `constants/46a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

noncomputable section

open scoped ENNReal
open MeasureTheory Set Metric

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

/-- The trivial endpoint estimate at `p = ∞`. -/
def upperBoundInfinity : Prop := ExtensionEstimate ⊤

private def sphereParam (t : ℝ × ℝ) : AmbientSpace :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.cos t.1 * Real.sin t.2, Real.sin t.1 * Real.sin t.2, Real.cos t.2]

private theorem sphereParam_contDiff : ContDiff ℝ 1 sphereParam := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact contDiff_fst.cos.mul contDiff_snd.sin
  · exact contDiff_fst.sin.mul contDiff_snd.sin
  · exact contDiff_snd.cos

private theorem sphere_subset_param_image :
    unitSphere ⊆ sphereParam '' (Icc (-Real.pi) Real.pi ×ˢ Icc 0 Real.pi) := by
  intro x hx
  have hxnorm : ‖x‖ = 1 := by simpa [unitSphere] using hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, hxnorm, add_assoc] using
      (EuclideanSpace.real_norm_sq_eq x).symm
  have hx2 : -1 ≤ x 2 ∧ x 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = Real.sin (Real.arccos (x 2)) := by
    rw [Real.sin_arccos, Complex.norm_def, Complex.normSq_apply]
    congr 1
    dsimp [z]
    nlinarith
  refine ⟨(Complex.arg z, Real.arccos (x 2)), ?_, ?_⟩
  · exact ⟨⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩,
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩⟩
  · ext i
    fin_cases i
    · simp [sphereParam, ← hz, mul_comm, z]
    · simp [sphereParam, ← hz, mul_comm, z]
    · simpa [sphereParam] using Real.cos_arccos hx2.1 hx2.2

private theorem surfaceMeasure_finite : IsFiniteMeasure surfaceMeasure := by
  let s : Set (ℝ × ℝ) := Icc (-Real.pi) Real.pi ×ˢ Icc 0 Real.pi
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := sphereParam_contDiff.contDiffOn.exists_lipschitzOnWith
    (by norm_num) ((convex_Icc (-Real.pi) Real.pi).prod (convex_Icc 0 Real.pi)) hs
  have hfinite : (Measure.hausdorffMeasure 2 : Measure AmbientSpace) unitSphere < ⊤ := by
    apply lt_of_le_of_lt (measure_mono sphere_subset_param_image)
    apply lt_of_le_of_lt (hK.hausdorffMeasure_image_le (by norm_num : 0 ≤ (2 : ℝ)))
    apply ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp))
    rw [hausdorffMeasure_prod_real]
    exact hs.measure_lt_top
  constructor
  rw [surfaceMeasure, Measure.restrict_apply_univ, Measure.euclideanHausdorffMeasure_def,
    smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfinite

/--
The statement that the trivial endpoint row holds: the extension estimate at `p = ∞`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `∞` (trivial).
-/
public theorem upperBoundInfinity_holds : upperBoundInfinity := by
  let := surfaceMeasure_finite
  refine ⟨surfaceMeasure univ, measure_lt_top _ _, ?_⟩
  intro f hf
  have hInt : Integrable f surfaceMeasure := hf.integrable le_top
  have hcont : Continuous (extension f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hInt
  have hbound : ENNReal.ofReal (∫ y, ‖f y‖ ∂surfaceMeasure) ≤
      surfaceMeasure univ * eLpNorm f ⊤ surfaceMeasure := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hInt,
      ← eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    simpa [mul_comm] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := 1) (q := ⊤) le_top hf.aestronglyMeasurable
  constructor
  · intro x
    simpa only [Circle.smul_def, smul_eq_mul] using
      (Real.fourierIntegral_convergent_iff x).2 hInt
  · rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    exact ae_of_all _ fun x => by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal
        (VectorFourier.norm_fourierIntegral_le_integral_norm
          Real.fourierChar surfaceMeasure (innerₗ AmbientSpace) f x)).trans hbound

end MathlibExt.Analysis.SphereRestrictionExponentWanted
