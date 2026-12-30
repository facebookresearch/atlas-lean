/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Planar averaging for the Newtonian potential

For `d > 0`, inversion about the singularity computes the average reciprocal distance
under the probability measure `planeLaw d`. For a real linear isometric embedding of
the plane into a finite-dimensional real inner product space, the upper bound also
applies to separation vectors outside the embedded plane.
-/

noncomputable section

open MeasureTheory EuclideanGeometry Set Real Filter
open scoped ENNReal RealInnerProductSpace

namespace HyperbolicMotions

private def kernel (d : ℝ) (y : ℂ) : ℝ := d / √(d ^ 2 + ‖y‖ ^ 2) ^ 3

private lemma kernel_pos {d : ℝ} (hd : 0 < d) (y : ℂ) : 0 < kernel d y := by
  unfold kernel
  positivity

private lemma measurable_kernel (d : ℝ) : Measurable (kernel d) := by
  unfold kernel
  fun_prop

private lemma integrable_unit : Integrable (kernel 1) := by
  have h : Integrable (fun x : ℂ ↦ (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [Complex.finrank_real_complex])
  refine h.congr (.of_forall fun x ↦ ?_)
  simp only [kernel, one_pow, sqrt_eq_rpow, one_div]
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_neg (by positivity)]
  norm_num

private def mass : ℝ≥0∞ := ENNReal.ofReal (∫ y, kernel 1 y)

private lemma mass_pos : 0 < mass := by
  rw [mass, ofReal_integral_eq_lintegral_ofReal integrable_unit
    (Eventually.of_forall fun y ↦ (kernel_pos one_pos y).le),
    lintegral_pos_iff_support (measurable_kernel 1).ennreal_ofReal]
  have h : Function.support (fun y ↦ ENNReal.ofReal (kernel 1 y)) = univ := by
    ext y
    simp [Function.mem_support, (ENNReal.ofReal_pos.mpr (kernel_pos one_pos y)).ne']
  rw [h]
  exact isOpen_univ.measure_pos volume univ_nonempty

private lemma kernel_mass {d : ℝ} (hd : 0 < d) :
    ∫⁻ y, ENNReal.ofReal (kernel d y) = mass := by
  have scale : kernel d = fun y ↦ (d ^ 2)⁻¹ * kernel 1 (d⁻¹ • y) := by
    ext y
    have e : √(1 + ‖d⁻¹ • y‖ ^ 2) = √(d ^ 2 + ‖y‖ ^ 2) / d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      conv_rhs => arg 2; rw [← Real.sqrt_sq hd.le]
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp
    simp only [kernel, one_pow, e]
    field_simp
  have hint : Integrable (kernel d) := by
    rw [scale]
    exact (integrable_unit.comp_smul (inv_ne_zero hd.ne')).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun y ↦ (kernel_pos hd y).le), scale, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (kernel 1) _ (hR := by positivity),
    Complex.finrank_real_complex, smul_eq_mul, inv_pow, inv_inv, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
  rfl

private lemma invert_plane (g : ℂ → ℝ≥0∞) :
    ∫⁻ y, g y = ∫⁻ w : ℂ, ENNReal.ofReal ((1 / ‖w‖) ^ 4) * g (inversion 0 1 w) := by
  let s : Set ℂ := {0}ᶜ
  have hr : (volume : Measure ℂ).restrict s = volume :=
    Measure.restrict_eq_self_of_ae_mem (volume.ae_ne 0)
  have hi : inversion 0 1 '' s = s := by
    have hn (x : ℂ) : inversion 0 1 x ∈ s ↔ x ∈ s :=
      not_congr (inversion_eq_center one_ne_zero)
    exact Subset.antisymm (image_subset_iff.mpr fun x hx ↦ (hn x).mpr hx)
      (fun x hx ↦ ⟨_, (hn x).mpr hx, inversion_inversion 0 one_ne_zero x⟩)
  let f' (w : ℂ) := (1 / dist w 0) ^ 2 •
    ((ℝ ∙ (w - 0))ᗮ.reflection : ℂ →L[ℝ] ℂ)
  have hj := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (s := s) (f' := f') (measurableSet_singleton 0).compl
    (fun x hx ↦ (hasFDerivAt_inversion hx).hasFDerivWithinAt)
    (inversion_injective 0 one_ne_zero).injOn g
  rw [hi, hr] at hj
  rw [hj]
  refine lintegral_congr fun w ↦ ?_
  change ENNReal.ofReal |LinearMap.det ((1 / dist w 0) ^ 2 •
    ((ℝ ∙ (w - 0))ᗮ.reflection.toLinearMap))| * _ = _
  rw [LinearMap.det_smul, Complex.finrank_real_complex, Submodule.det_reflection, abs_mul,
    abs_pow, abs_of_nonneg (by positivity : 0 ≤ (1 / dist w 0) ^ 2), abs_pow, abs_neg,
    abs_one, one_pow, mul_one, dist_zero_right, ← pow_mul]

private lemma invert_kernel {d : ℝ} (hd : 0 < d) (z w : ℂ) (hw : w ≠ 0) :
    let D := d ^ 2 + ‖z‖ ^ 2
    (1 / ‖w‖) ^ 4 * (kernel d (z + inversion 0 1 w) * ‖w‖) =
      (√D)⁻¹ * kernel (d / D) (D⁻¹ • z + w) := by
  intro D
  have hD : 0 < D := by unfold D; positivity
  have hp := norm_pos_iff.mpr hw
  have he : d ^ 2 + ‖z + inversion 0 1 w‖ ^ 2 =
      D * ((d / D) ^ 2 + ‖D⁻¹ • z + w‖ ^ 2) / ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [inversion, vsub_eq_sub, vadd_eq_add, add_zero, sub_zero, dist_zero_right,
      real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (1 / ‖w‖)), abs_of_pos (inv_pos.mpr hD)]
    field_simp
    unfold D
    ring
  unfold kernel
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_mul hD.le, Real.sqrt_sq hp.le]
  have hs := Real.sq_sqrt hD.le
  have hq : 0 < √D := by positivity
  field_simp
  nlinarith [hs]

private lemma planar_average {d : ℝ} (hd : 0 < d) (z : ℂ) :
    ∫⁻ y, ENNReal.ofReal (kernel d y) * (‖y - z‖ₑ)⁻¹ =
      ENNReal.ofReal (√(d ^ 2 + ‖z‖ ^ 2))⁻¹ * mass := by
  let D := d ^ 2 + ‖z‖ ^ 2
  have hD : 0 < D := by unfold D; positivity
  rw [← lintegral_add_left_eq_self _ z, invert_plane, ← kernel_mass (div_pos hd hD),
    ← lintegral_const_mul _ (measurable_kernel _).ennreal_ofReal,
    ← lintegral_add_left_eq_self (fun y ↦ ENNReal.ofReal (√D)⁻¹ *
      ENNReal.ofReal (kernel (d / D) y)) (D⁻¹ • z)]
  refine lintegral_congr_ae ?_
  filter_upwards [volume.ae_ne (0 : ℂ)] with w hw
  have hn : ‖inversion (0 : ℂ) 1 w‖ = ‖w‖⁻¹ := by
    simpa using dist_inversion_center (0 : ℂ) w 1
  rw [add_sub_cancel_left, ← ofReal_norm, hn,
    ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hw), inv_inv,
    ← ENNReal.ofReal_mul (kernel_pos hd _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), invert_kernel hd z w hw]

private lemma mass_ne_top : mass ≠ ∞ := ENNReal.ofReal_ne_top

/-- The probability measure on the plane with density proportional to
`d / (d² + ‖y‖²)^(3/2)`, for `d > 0`. -/
public def planeLaw (d : ℝ) : Measure ℂ :=
  mass⁻¹ • volume.withDensity (fun y ↦ ENNReal.ofReal (kernel d y))

/-- For every real `d > 0`, the measure `planeLaw d` on the complex plane has total mass one. -/
public theorem planeLaw_prob {d : ℝ} (hd : 0 < d) : IsProbabilityMeasure (planeLaw d) := by
  constructor
  rw [planeLaw, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    kernel_mass hd, smul_eq_mul, ENNReal.inv_mul_cancel mass_pos.ne' mass_ne_top]

private lemma average {d : ℝ} (hd : 0 < d) (z : ℂ) :
    ∫⁻ y, (‖y - z‖ₑ)⁻¹ ∂planeLaw d = ENNReal.ofReal (√(d ^ 2 + ‖z‖ ^ 2))⁻¹ := by
  rw [planeLaw, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_kernel d).ennreal_ofReal (by fun_prop), smul_eq_mul]
  simp only [Pi.mul_apply, planar_average hd, mul_left_comm mass⁻¹,
    ENNReal.inv_mul_cancel mass_pos.ne' mass_ne_top, mul_one]

private lemma average_smul {d : ℝ} (hd : 0 < d) (z : ℂ) (s : ℝ) :
    ∫⁻ y, (‖z + s • y‖ₑ)⁻¹ ∂planeLaw d ≤
      (ENNReal.ofReal (max ‖z‖ (|s| * d)))⁻¹ := by
  have := planeLaw_prob hd
  by_cases hs : s = 0
  · simp [hs, ofReal_norm]
  let q := -(s⁻¹ • z)
  have he (y : ℂ) : z + s • y = s • (y - q) := by
    rw [show q = -(s⁻¹ • z) from rfl, sub_neg_eq_add, smul_add, smul_inv_smul₀ hs, add_comm]
  have hq : ‖z‖ = |s| * ‖q‖ := by
    rw [show q = -(s⁻¹ • z) from rfl, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
      mul_inv_cancel_left₀ (abs_ne_zero.mpr hs)]
  have hs' := (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr hs))
  simp_rw [he, ← ofReal_norm, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.mul_inv (Or.inl hs') (Or.inl ENNReal.ofReal_ne_top), ofReal_norm]
  rw [lintegral_const_mul _ (by fun_prop), average hd,
    ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.mul_inv (Or.inl hs') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  apply ENNReal.inv_le_inv.mpr
  apply ENNReal.ofReal_le_ofReal
  rw [hq]
  exact max_le (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) (abs_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space `E` of dimension at least two, there exists
a real linear isometric embedding of the complex plane into `E`. -/
public theorem exists_plane (hE : 2 ≤ Module.finrank ℝ E) : Nonempty (ℂ →ₗᵢ[ℝ] E) := by
  classical
  let v := (stdOrthonormalBasis ℝ E).orthonormal.comp (Fin.castLE hE) (Fin.castLE_injective hE)
  let b := (OrthonormalBasis.span v Finset.univ).reindex
    (Equiv.subtypeUnivEquiv (by simp : ∀ i : Fin 2, i ∈ (Finset.univ : Finset (Fin 2))))
  exact ⟨(Submodule.subtypeₗᵢ _).comp (Complex.isometryOfOrthonormal b).toLinearIsometry⟩

private lemma project_le (A : ℂ →ₗᵢ[ℝ] E) (z : E) :
    ∃ p : ℂ, ‖p‖ ≤ ‖z‖ ∧ ∀ y, ⟪p, y⟫ = ⟪z, A y⟫ := by
  let p := ContinuousLinearMap.adjoint A.toContinuousLinearMap z
  have hp (y : ℂ) : ⟪p, y⟫ = ⟪z, A y⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  refine ⟨p, ?_, hp⟩
  have h := real_inner_le_norm z (A p)
  rw [← hp, real_inner_self_eq_norm_sq, A.norm_map] at h
  nlinarith [norm_nonneg z, norm_nonneg p]

/-- For `d > 0`, let `A` be a real linear isometric embedding of the complex plane into a
finite-dimensional real inner product space. For every vector `z` and real `s`, the mean
reciprocal norm of `z + s • A y` under `planeLaw d` is at most the reciprocal of
`max ‖z‖ (|s| * d)`. Reciprocals at zero are infinite. -/
public theorem average_reciprocal {d : ℝ} (hd : 0 < d) (A : ℂ →ₗᵢ[ℝ] E) (z : E) (s : ℝ) :
    ∫⁻ y, (‖z + s • A y‖ₑ)⁻¹ ∂planeLaw d ≤
      (ENNReal.ofReal (max ‖z‖ (|s| * d)))⁻¹ := by
  obtain ⟨p, hp, he⟩ := project_le A z
  have aux (q : ℂ) (u : ℝ) (h : ∀ y, ‖q + u • y‖ ^ 2 ≤ ‖z + s • A y‖ ^ 2) :
      ∫⁻ y, (‖z + s • A y‖ₑ)⁻¹ ∂planeLaw d ≤
        (ENNReal.ofReal (max ‖q‖ (|u| * d)))⁻¹ := by
    refine le_trans (lintegral_mono fun y ↦ ?_) (average_smul hd q u)
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h y)))
  rcases le_total ‖z‖ (|s| * d) with hs | hs
  · rw [max_eq_right hs, ← max_eq_right (hp.trans hs)]
    apply aux p s
    intro y
    rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
      norm_smul, norm_smul, A.norm_map, he]
    nlinarith [norm_nonneg p]
  rw [max_eq_left hs]
  -- Keep the mixed inner product, but shorten the perturbation and lengthen the projection.
  by_cases h : p = 0
  · have := planeLaw_prob hd
    calc
      _ ≤ ∫⁻ _ : ℂ, (‖z‖ₑ)⁻¹ ∂planeLaw d := by
        refine lintegral_mono fun y ↦ ENNReal.inv_le_inv.mpr ?_
        rw [← ofReal_norm, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [norm_add_sq_real, real_inner_smul_right, ← he, h, inner_zero_left]
        nlinarith
      _ = _ := by simp [ofReal_norm]
  let k := ‖p‖ / ‖z‖
  have hp' := norm_pos_iff.mpr h
  have hz := hp'.trans_le hp
  have hk : 0 < k := div_pos hp' hz
  have hk' : k ≤ 1 := (div_le_one hz).mpr hp
  have hq : ‖k⁻¹ • p‖ = ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
    unfold k
    field_simp
  refine le_trans (aux (k⁻¹ • p) (s * k) ?_) (ENNReal.inv_le_inv.mpr
    (ENNReal.ofReal_le_ofReal (hq ▸ le_max_left _ _)))
  intro y
  rw [norm_add_sq_real, norm_add_sq_real, hq, real_inner_smul_right, real_inner_smul_left,
    he, real_inner_smul_right, norm_smul, norm_smul, A.norm_map, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_pos hk]
  have hm : s * k * (k⁻¹ * ⟪z, A y⟫) = s * ⟪z, A y⟫ := by field_simp
  rw [hm]
  gcongr
  exact mul_le_of_le_one_right (abs_nonneg _) hk'

private lemma cost_bound {d : ℝ} (hd : 0 < d) (y : ℂ) (hy : y ≠ 0) :
    kernel d y * min (‖y‖ ^ 2) 1 ≤ 8 * d * (kernel 1 y + kernel 1 y * ‖y‖⁻¹) := by
  have hr := norm_pos_iff.mpr hy
  have hb : ‖y‖ ≤ √(d ^ 2 + ‖y‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hc := kernel_pos one_pos y
  have h : kernel d y ≤ d / ‖y‖ ^ 3 := by
    unfold kernel
    gcongr
  rcases le_total ‖y‖ 1 with hu | hu
  · have he : 1 / (2 : ℝ) ^ 3 ≤ kernel 1 y := by
      unfold kernel
      gcongr
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    calc
      _ ≤ d / ‖y‖ ^ 3 * ‖y‖ ^ 2 := by gcongr; exact min_le_left _ _
      _ = 8 * d * (1 / (2 : ℝ) ^ 3 * ‖y‖⁻¹) := by field_simp; ring
      _ ≤ 8 * d * (kernel 1 y * ‖y‖⁻¹) := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hc.le
  · have he : 1 / (2 * ‖y‖) ^ 3 ≤ kernel 1 y := by
      unfold kernel
      gcongr
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc
      _ ≤ d / ‖y‖ ^ 3 * 1 := by gcongr; exact min_le_right _ _
      _ = 8 * d * (1 / (2 * ‖y‖) ^ 3) := by field_simp; ring
      _ ≤ 8 * d * kernel 1 y := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- Under `planeLaw d` for `d > 0`, the mean squared norm clipped at one is at most `16 * d`. -/
public theorem planeLaw_cost {d : ℝ} (hd : 0 < d) :
    ∫⁻ y, ENNReal.ofReal (min (‖y‖ ^ 2) 1) ∂planeLaw d ≤ ENNReal.ofReal (16 * d) := by
  let F (y : ℂ) := ENNReal.ofReal (kernel 1 y)
  have hF : Measurable F := (measurable_kernel 1).ennreal_ofReal
  have h1 : ∫⁻ y, F y = mass := kernel_mass one_pos
  have h2 : ∫⁻ y, F y * (‖y‖ₑ)⁻¹ = mass := by
    simpa [F] using planar_average one_pos 0
  rw [planeLaw, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_kernel d).ennreal_ofReal (by fun_prop), smul_eq_mul]
  calc
    _ ≤ mass⁻¹ * ∫⁻ y, ENNReal.ofReal (8 * d) * (F y + F y * (‖y‖ₑ)⁻¹) := by
      apply mul_le_mul_right
      refine lintegral_mono_ae ?_
      filter_upwards [volume.ae_ne (0 : ℂ)] with y hy
      simp only [Pi.mul_apply, F, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hy),
        ← ENNReal.ofReal_mul (kernel_pos hd y).le, ← ENNReal.ofReal_mul (kernel_pos one_pos y).le]
      have hk := kernel_pos one_pos y
      rw [← ENNReal.ofReal_add hk.le (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (cost_bound hd y hy)
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left hF, h1, h2, mul_left_comm,
        mul_add, ENNReal.inv_mul_cancel mass_pos.ne' mass_ne_top, mul_add, mul_one,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end HyperbolicMotions
