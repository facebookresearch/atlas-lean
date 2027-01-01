/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Cauchy–Green transform and the Cauchy–Pompeiu formula

For compactly supported `C¹` functions, the Cauchy–Green transform inverts the Wirtinger
derivative `∂̄` on both sides. The proof at the origin uses the fundamental theorem of calculus
in the radial and angular directions, as in the proof of Hartogs' extension theorem.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Proposition
  1.3.7 (here in one variable).
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland
  (1990), Theorems 1.2.1 and 1.2.2.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.HartogsWanted

/-- **The Wirtinger derivative with respect to z̄.** For $f : \mathbb{C} \to \mathbb{C}$ and
$z \in \mathbb{C}$, the Wirtinger derivative of $f$ at $z$ is
$\frac{\partial f}{\partial \bar z}(z) = \frac{1}{2}\bigl(Df(z)(1) + i\,Df(z)(i)\bigr)$, where
$Df(z)$ is the real derivative of $f$ at $z$, taken to be $0$ when $f$ is not real differentiable
at $z$. When $f$ is real differentiable at $z$, this equals
$\frac{1}{2}\bigl(\frac{\partial f}{\partial x}(z) + i\,\frac{\partial f}{\partial y}(z)\bigr)$. -/
noncomputable def barDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

end MathlibExt.Analysis.Complex.HartogsWanted

open MeasureTheory Set Filter Topology MathlibExt.Analysis.Complex.HartogsWanted
open scoped Convolution

noncomputable section

namespace Complex

/-! ### The kernel and the transform -/

/-- The *Cauchy–Green kernel* `z ↦ (π z)⁻¹` on `ℂ` (with `0⁻¹ = 0`). -/
def cauchyGreenKernel (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * z⁻¹

/-- The Cauchy–Green kernel is locally integrable on `ℂ`. -/
theorem locallyIntegrable_cauchyGreenKernel :
    LocallyIntegrable cauchyGreenKernel (volume : Measure ℂ) := by
  refine locallyIntegrable_of_norm_le_rpow
    (E := ℂ) (F := ℂ) (μ := volume) (C := Real.pi⁻¹) (α := 1)
    (by norm_num [Complex.finrank_real_complex])
    (by norm_num [Complex.finrank_real_complex]) ?_ ?_
  · apply ae_of_all
    intro z
    simp only [cauchyGreenKernel, norm_mul, norm_inv, Real.rpow_neg_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact le_rfl
  · change AEStronglyMeasurable (fun z : ℂ ↦ (Real.pi : ℂ)⁻¹ * z⁻¹) volume
    exact (measurable_const.mul measurable_id.inv).aestronglyMeasurable

/-- The *Cauchy–Green transform* of `g : ℂ → ℂ`: the convolution of `g` with the Cauchy–Green
kernel, `T g (z) = ∫ (π t)⁻¹ g(z - t) dt`, equivalently `π⁻¹ ∫ g(w) / (z - w) dw`
(`Complex.cauchyGreenTransform_apply'`). -/
def cauchyGreenTransform (g : ℂ → ℂ) : ℂ → ℂ :=
  cauchyGreenKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g

/-- The Cauchy–Green transform as an integral: `T g (z) = ∫ π⁻¹ t⁻¹ g(z - t) dt`. -/
theorem cauchyGreenTransform_apply (g : ℂ → ℂ) (z : ℂ) :
    cauchyGreenTransform g z = ∫ t, (Real.pi : ℂ)⁻¹ * t⁻¹ * g (z - t) :=
  rfl

/-- The Cauchy–Green transform in the form `T g (z) = π⁻¹ ∫ g(w) / (z - w) dw`. -/
theorem cauchyGreenTransform_apply' (g : ℂ → ℂ) (z : ℂ) :
    cauchyGreenTransform g z = (Real.pi : ℂ)⁻¹ * ∫ w, g w / (z - w) := by
  rw [cauchyGreenTransform_apply, ← integral_const_mul,
    ← integral_sub_left_eq_self (fun w => (Real.pi : ℂ)⁻¹ * (g w / (z - w))) volume z]
  congr 1 with t
  simp only [sub_sub_cancel]
  ring

section CompactSupport

variable {g : ℂ → ℂ}

/-- If `g : ℂ → ℂ` is `Cⁿ` (for `n : ℕ∞`) and has compact support, its Cauchy–Green transform is
`Cⁿ`. -/
theorem contDiff_cauchyGreenTransform {n : ℕ∞} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (cauchyGreenTransform g) :=
  hgc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_cauchyGreenKernel hg

/-- If `g : ℂ → ℂ` is `C¹` with compact support, the real derivative of its Cauchy–Green transform
at `z` is the convolution of the kernel with the derivative of `g`. -/
theorem hasFDerivAt_cauchyGreenTransform (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g)
    (z : ℂ) :
    HasFDerivAt (cauchyGreenTransform g)
      ((cauchyGreenKernel ⋆[(ContinuousLinearMap.mul ℝ ℂ).precompR ℂ, volume] fderiv ℝ g) z) z :=
  hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_cauchyGreenKernel hg z

/-- If `g : ℂ → ℂ` is `C¹` with compact support, the real derivative of its Cauchy–Green transform
in a direction `v` is the transform of the derivative of `g` in the direction `v`:
`D(T g)(z) v = T (w ↦ Dg(w) v) (z)`. -/
theorem fderiv_cauchyGreenTransform_apply (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g)
    (z v : ℂ) :
    fderiv ℝ (cauchyGreenTransform g) z v =
      cauchyGreenTransform (fun w => fderiv ℝ g w v) z := by
  rw [(hasFDerivAt_cauchyGreenTransform hgc hg z).fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_cauchyGreenKernel (hgc.fderiv ℝ) (hg.continuous_fderiv (by norm_num)) z v

/-- If `g : ℂ → ℂ` is `C¹` with compact support, the Wirtinger derivative of its Cauchy–Green
transform is the transform of its Wirtinger derivative: `∂(T g)/∂z̄ = T (∂g/∂z̄)`. -/
theorem barDeriv_cauchyGreenTransform_eq_cauchyGreenTransform_barDeriv
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (z : ℂ) :
    barDeriv (cauchyGreenTransform g) z = cauchyGreenTransform (barDeriv g) z := by
  have hDf : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hconv_one := (hgc.fderiv_apply ℝ (1 : ℂ)).convolutionExists_right
    (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_cauchyGreenKernel
    ((continuous_clm_apply.mp hDf) 1)
  have hconv_I := (hgc.fderiv_apply ℝ Complex.I).convolutionExists_right
    (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_cauchyGreenKernel
    ((continuous_clm_apply.mp hDf) Complex.I)
  rw [barDeriv, fderiv_cauchyGreenTransform_apply hgc hg, fderiv_cauchyGreenTransform_apply hgc hg,
    cauchyGreenTransform, cauchyGreenTransform, cauchyGreenTransform]
  simp only [convolution_def]
  change (2 : ℂ)⁻¹ *
      ((∫ t, cauchyGreenKernel t * fderiv ℝ g (z - t) 1) +
        Complex.I * ∫ t, cauchyGreenKernel t * fderiv ℝ g (z - t) Complex.I) =
    ∫ t, cauchyGreenKernel t * barDeriv g (z - t)
  have hone : Integrable (fun t ↦ cauchyGreenKernel t * fderiv ℝ g (z - t) 1) volume :=
    hconv_one z
  have hI : Integrable (fun t ↦ cauchyGreenKernel t * fderiv ℝ g (z - t) Complex.I) volume :=
    hconv_I z
  rw [← integral_const_mul, ← integral_add hone (hI.const_mul Complex.I), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [barDeriv]
  ring

end CompactSupport

/-! ### The Cauchy–Pompeiu formula -/

namespace CauchyGreen

/-- The point `cos θ + i sin θ` of the unit circle. -/
private def unitCircle (θ : ℝ) : ℂ :=
  Real.cos θ + Real.sin θ * Complex.I

private theorem unitCircle_ne_zero (θ : ℝ) : unitCircle θ ≠ 0 := by
  rw [← norm_ne_zero_iff]
  simp [unitCircle, Complex.norm_cos_add_sin_mul_I]

private theorem continuous_unitCircle : Continuous unitCircle := by
  unfold unitCircle
  fun_prop

/-- The Wirtinger derivative in polar coordinates: for a real-linear `L : ℂ → ℂ` and `e` on the
unit circle, `e⁻¹ · ½ (L 1 + i L i) = ½ (L e + i L (i e))`. -/
private theorem barDeriv_polar_identity (L : ℂ →L[ℝ] ℂ) (θ : ℝ) :
    (unitCircle θ)⁻¹ * ((2 : ℂ)⁻¹ * (L 1 + Complex.I * L Complex.I)) =
      (2 : ℂ)⁻¹ * (L (unitCircle θ) + Complex.I * L (Complex.I * unitCircle θ)) := by
  set c := Real.cos θ
  set s := Real.sin θ
  have heq : unitCircle θ = c • (1 : ℂ) + s • Complex.I := by
    simp [unitCircle, c, s, RCLike.real_smul_eq_coe_mul]
  have hIeq : Complex.I * unitCircle θ = (-s) • (1 : ℂ) + c • Complex.I := by
    rw [heq]
    simp only [mul_add, mul_smul_comm, Complex.I_mul_I, mul_one, smul_neg]
    simp only [RCLike.real_smul_eq_coe_mul]
    push_cast
    ring
  have heinv : (unitCircle θ)⁻¹ = (c : ℂ) - s * Complex.I := by
    have heexp : unitCircle θ = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      simp [unitCircle]
    rw [heexp, ← Complex.exp_neg,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [c, s, sub_eq_add_neg]
  rw [heinv, hIeq, heq, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [RCLike.real_smul_eq_coe_mul]
  push_cast
  linear_combination (-(2 : ℂ)⁻¹ * s * L Complex.I) * Complex.I_sq

private theorem hasDerivAt_polar_radius {h : ℂ → ℂ} (hh : Differentiable ℝ h) (r θ : ℝ) :
    HasDerivAt (fun ρ : ℝ ↦ h ((ρ : ℂ) * unitCircle θ))
      (fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ)) r := by
  have hin : HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ) * unitCircle θ) (unitCircle θ) r := by
    convert ((hasDerivAt_id (𝕜 := ℝ) (x := r)).smul_const (unitCircle θ)) using 1 <;>
      simp [RCLike.real_smul_eq_coe_mul]
  exact (hh ((r : ℂ) * unitCircle θ)).hasFDerivAt.comp_hasDerivAt r hin

private theorem circle_eq (r : ℝ) :
    (fun φ : ℝ ↦ (r : ℂ) * unitCircle φ) = circleMap 0 r := by
  funext φ
  simp [circleMap, unitCircle, Complex.exp_mul_I]

private theorem hasDerivAt_polar_angle {h : ℂ → ℂ} (hh : Differentiable ℝ h) (r θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ h ((r : ℂ) * unitCircle φ))
      (fderiv ℝ h ((r : ℂ) * unitCircle θ) ((r : ℂ) * Complex.I * unitCircle θ)) θ := by
  have hin : HasDerivAt (fun φ : ℝ ↦ (r : ℂ) * unitCircle φ)
      ((r : ℂ) * Complex.I * unitCircle θ) θ := by
    rw [circle_eq]
    convert hasDerivAt_circleMap 0 r θ using 1
    simp [circleMap, unitCircle, Complex.exp_mul_I]
    ring
  exact (hh ((r : ℂ) * unitCircle θ)).hasFDerivAt.comp_hasDerivAt θ hin

private theorem integral_inv_mul_barDeriv_eq_polar (h : ℂ → ℂ) :
    (∫ z : ℂ, z⁻¹ * barDeriv h z) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (unitCircle p.2)⁻¹ * barDeriv h ((p.1 : ℂ) * unitCircle p.2) := by
  rw [← Complex.integral_comp_polarCoord_symm (fun z : ℂ ↦ z⁻¹ * barDeriv h z)]
  change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 • ((Complex.polarCoord.symm p)⁻¹ * barDeriv h (Complex.polarCoord.symm p))) = _
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  simp only [Complex.polarCoord_symm_apply]
  change (p.1 : ℂ) * (((p.1 : ℂ) * unitCircle p.2)⁻¹ *
      barDeriv h ((p.1 : ℂ) * unitCircle p.2)) =
    (unitCircle p.2)⁻¹ * barDeriv h ((p.1 : ℂ) * unitCircle p.2)
  field_simp [ne_of_gt hp.1, unitCircle_ne_zero]

private theorem norm_mul_unitCircle (r θ : ℝ) : ‖(r : ℂ) * unitCircle θ‖ = |r| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp [unitCircle, Complex.norm_cos_add_sin_mul_I]

private theorem integrableOn_polar_fderiv {h : ℂ → ℂ} (hhc : HasCompactSupport h)
    (hh : ContDiff ℝ 1 h) {v : ℝ → ℂ} (hv : Continuous v) :
    IntegrableOn (fun p : ℝ × ℝ ↦ fderiv ℝ h ((p.1 : ℂ) * unitCircle p.2) (v p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  set φ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ h ((p.1 : ℂ) * unitCircle p.2) (v p.2)
  have hDf : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  have hpoint : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * unitCircle p.2) :=
    (continuous_ofReal.comp continuous_fst).mul (continuous_unitCircle.comp continuous_snd)
  have hφ : Continuous φ := (hDf.comp hpoint).clm_apply (hv.comp continuous_snd)
  obtain ⟨R, -, hR⟩ := hhc.isCompact.isBounded.exists_pos_norm_lt
  set q : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc (-Real.pi) Real.pi
  have hq : IsCompact q := isCompact_Icc.prod isCompact_Icc
  have hind : Integrable (q.indicator φ) :=
    (hφ.continuousOn.integrableOn_compact hq).integrable_indicator hq.measurableSet
  apply hind.integrableOn.congr_fun _ (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  by_cases hpR : p.1 ≤ R
  · rw [indicator_of_mem]
    exact ⟨⟨hp.1.le, hpR⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  · rw [indicator_of_notMem (fun hpq : p ∈ q => hpR hpq.1.2)]
    have hz : (p.1 : ℂ) * unitCircle p.2 ∉ tsupport h := by
      intro hz
      have hnorm := hR _ hz
      rw [norm_mul_unitCircle, abs_of_pos hp.1] at hnorm
      exact hpR hnorm.le
    simp [φ, fderiv_of_notMem_tsupport ℝ hz]

private theorem integral_polar_radius {h : ℂ → ℂ} (hhc : HasCompactSupport h)
    (hh : ContDiff ℝ 1 h) (θ : ℝ) :
    (∫ r in Ioi (0 : ℝ), fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ)) = -h 0 := by
  set q : ℝ → ℂ := fun r ↦ h ((r : ℂ) * unitCircle θ)
  have hline : ContDiff ℝ 1 (fun r : ℝ ↦ (r : ℂ) * unitCircle θ) := by
    simpa [RCLike.real_smul_eq_coe_mul] using
      (contDiff_id.smul_const (unitCircle θ) : ContDiff ℝ 1 (fun r : ℝ ↦ r • unitCircle θ))
  have hq : ContDiff ℝ 1 q := hh.comp hline
  obtain ⟨R, -, hR⟩ := hhc.isCompact.isBounded.exists_pos_norm_lt
  have hqc : HasCompactSupport q := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro r hr
    have hnorm := hR _ (subset_closure hr : (r : ℂ) * unitCircle θ ∈ tsupport h)
    rw [norm_mul_unitCircle] at hnorm
    exact ⟨(neg_lt_of_abs_lt hnorm).le, (lt_of_abs_lt hnorm).le⟩
  calc (∫ r in Ioi (0 : ℝ), fderiv ℝ h ((r : ℂ) * unitCircle θ) (unitCircle θ))
      = ∫ r in Ioi (0 : ℝ), deriv q r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r _
        exact (hasDerivAt_polar_radius (hh.differentiable (by norm_num)) r θ).deriv.symm
    _ = -q 0 := hqc.integral_Ioi_deriv_eq hq 0
    _ = -h 0 := by simp [q]

private theorem integral_polar_angle {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h) {r : ℝ} (hr : 0 < r) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      Complex.I * fderiv ℝ h ((r : ℂ) * unitCircle θ) (Complex.I * unitCircle θ)) = 0 := by
  set q : ℝ → ℂ := fun θ ↦ h ((r : ℂ) * unitCircle θ)
  have hinner : ContDiff ℝ 1 (fun θ : ℝ ↦ (r : ℂ) * unitCircle θ) := by
    rw [circle_eq]
    exact contDiff_circleMap 0 r
  have hq : ContDiff ℝ 1 q := hh.comp hinner
  have hrewrite (θ : ℝ) :
      Complex.I * fderiv ℝ h ((r : ℂ) * unitCircle θ) (Complex.I * unitCircle θ) =
        (Complex.I * (r : ℂ)⁻¹) * deriv q θ := by
    rw [(hasDerivAt_polar_angle (hh.differentiable (by norm_num)) r θ).deriv,
      show (r : ℂ) * Complex.I * unitCircle θ = r • (Complex.I * unitCircle θ) by
        simp [RCLike.real_smul_eq_coe_mul, mul_assoc], map_smul]
    simp only [RCLike.real_smul_eq_coe_mul]
    field_simp [hr.ne']
    exact mul_comm _ _
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  calc (∫ θ in Ioo (-Real.pi) Real.pi,
        Complex.I * fderiv ℝ h ((r : ℂ) * unitCircle θ) (Complex.I * unitCircle θ))
      = (Complex.I * (r : ℂ)⁻¹) * ∫ θ in Ioo (-Real.pi) Real.pi, deriv q θ := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun θ _ => hrewrite θ
    _ = (Complex.I * (r : ℂ)⁻¹) * ∫ θ in (-Real.pi)..Real.pi, deriv q θ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]
    _ = (Complex.I * (r : ℂ)⁻¹) * (q Real.pi - q (-Real.pi)) := by
      rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc hq.contDiffOn hpi]
    _ = 0 := by simp [q, unitCircle]

end CauchyGreen

open CauchyGreen

/-- **The Cauchy–Pompeiu formula at the origin.** If `h : ℂ → ℂ` is `C¹` with compact support,
then `∫ (∂h/∂z̄)(z) / z dz = -π h(0)`. -/
theorem integral_inv_mul_barDeriv {h : ℂ → ℂ} (hhc : HasCompactSupport h) (hh : ContDiff ℝ 1 h) :
    (∫ z : ℂ, z⁻¹ * barDeriv h z) = -(Real.pi : ℂ) * h 0 := by
  set S := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  set radial : ℝ × ℝ → ℂ := fun p ↦
    fderiv ℝ h ((p.1 : ℂ) * unitCircle p.2) (unitCircle p.2)
  set angular : ℝ × ℝ → ℂ := fun p ↦
    Complex.I * fderiv ℝ h ((p.1 : ℂ) * unitCircle p.2) (Complex.I * unitCircle p.2)
  have hradial : IntegrableOn radial S := integrableOn_polar_fderiv hhc hh continuous_unitCircle
  have hangular : IntegrableOn angular S :=
    (integrableOn_polar_fderiv hhc hh (v := fun θ ↦ Complex.I * unitCircle θ)
      (continuous_const.mul continuous_unitCircle)).const_mul Complex.I
  have hradialIntegral : (∫ p in S, radial p) = -(2 * Real.pi : ℝ) * h 0 := by
    calc (∫ p in S, radial p)
        = ∫ p in Ioo (-Real.pi) Real.pi ×ˢ Ioi (0 : ℝ), radial p.swap :=
          (setIntegral_prod_swap (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi) radial).symm
      _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0 : ℝ), radial (r, θ) := by
        simpa only [Measure.volume_eq_prod, Function.comp_apply, Prod.swap_prod_mk] using
          (setIntegral_prod (radial ∘ Prod.swap) hradial.swap)
      _ = ∫ _θ in Ioo (-Real.pi) Real.pi, -h 0 :=
        setIntegral_congr_fun measurableSet_Ioo fun θ _ => integral_polar_radius hhc hh θ
      _ = -(2 * Real.pi : ℝ) * h 0 := by
        have hpi : 0 ≤ Real.pi - -Real.pi := by linarith [Real.pi_pos]
        rw [integral_const]
        simp only [Measure.restrict_apply_univ, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal hpi, Complex.real_smul]
        push_cast
        ring
  have hangularIntegral : (∫ p in S, angular p) = 0 := by
    calc (∫ p in S, angular p)
        = ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, angular (r, θ) := by
          simpa only [Measure.volume_eq_prod] using setIntegral_prod angular hangular
      _ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr => integral_polar_angle hh hr
  rw [integral_inv_mul_barDeriv_eq_polar]
  calc (∫ p in S, (unitCircle p.2)⁻¹ * barDeriv h ((p.1 : ℂ) * unitCircle p.2))
      = ∫ p in S, (2 : ℂ)⁻¹ * (radial p + angular p) := by
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
        rw [barDeriv, barDeriv_polar_identity]
    _ = (2 : ℂ)⁻¹ * ((∫ p in S, radial p) + ∫ p in S, angular p) := by
      rw [integral_const_mul, integral_add hradial hangular]
    _ = -(Real.pi : ℂ) * h 0 := by
      rw [hradialIntegral, hangularIntegral]
      push_cast
      ring

private theorem barDeriv_const_sub {g : ℂ → ℂ} (hg : Differentiable ℝ g) (z t : ℂ) :
    barDeriv (fun w ↦ g (z - w)) t = -barDeriv g (z - t) := by
  have hcomp : HasFDerivAt (fun w ↦ g (z - w))
      (fderiv ℝ g (z - t) ∘L (-(1 : ℂ →L[ℝ] ℂ))) t :=
    (hg (z - t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub z)
  rw [barDeriv, barDeriv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, one_apply_eq_self,
    map_neg]
  ring

private theorem integral_inv_mul_barDeriv_const_sub
    {g : ℂ → ℂ} (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (z : ℂ) :
    (∫ t : ℂ, t⁻¹ * barDeriv g (z - t)) = (Real.pi : ℂ) * g z := by
  let h : ℂ → ℂ := fun t ↦ g (z - t)
  have hhc : HasCompactSupport h := by
    simpa only [h, Function.comp_def, Homeomorph.subLeft,
      Homeomorph.homeomorph_mk_coe, Equiv.subLeft_apply] using
      hgc.comp_homeomorph (Homeomorph.subLeft z)
  have hh : ContDiff ℝ 1 h := by
    have hinner : ContDiff ℝ 1 (fun t : ℂ ↦ z - t) :=
      contDiff_const.sub contDiff_id
    simpa only [h, Function.comp_def] using hg.comp hinner
  have hcore := integral_inv_mul_barDeriv hhc hh
  calc
    (∫ t : ℂ, t⁻¹ * barDeriv g (z - t)) =
        -(∫ t : ℂ, t⁻¹ * barDeriv h t) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with t
      rw [barDeriv_const_sub (hg.differentiable (by norm_num))]
      ring
    _ = -(-(Real.pi : ℂ) * h 0) := by rw [hcore]
    _ = (Real.pi : ℂ) * g z := by simp [h]

/-- **The Cauchy–Pompeiu formula.** If `g : ℂ → ℂ` is `C¹` with compact support, then `g` is the
Cauchy–Green transform of its Wirtinger derivative:
`g(z) = π⁻¹ ∫ (∂g/∂z̄)(w) / (z - w) dw` for every `z`. -/
theorem cauchyGreenTransform_barDeriv {g : ℂ → ℂ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ 1 g) : cauchyGreenTransform (barDeriv g) = g := by
  funext z
  rw [cauchyGreenTransform_apply]
  simp only [mul_assoc]
  rw [integral_const_mul, integral_inv_mul_barDeriv_const_sub hgc hg z,
    inv_mul_cancel_left₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)]

/-! ### Solving the `∂̄`-equation -/

/-- **The Cauchy–Green transform solves the `∂̄`-equation.** If `g : ℂ → ℂ` is `C¹` with compact
support, then `∂(T g)/∂z̄ = g`. -/
theorem barDeriv_cauchyGreenTransform {g : ℂ → ℂ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ 1 g) (z : ℂ) : barDeriv (cauchyGreenTransform g) z = g z := by
  rw [barDeriv_cauchyGreenTransform_eq_cauchyGreenTransform_barDeriv hgc hg,
    cauchyGreenTransform_barDeriv hgc hg]

end Complex
