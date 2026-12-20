/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.MeasureTheory.Geometry.SphericalCoordinates

/-! # Gravitational field and circular velocity of a spherical mass distribution -/

open MeasureTheory Set Real

namespace WantedExt.Physics

local notation "V" => EuclideanSpace ℝ (Fin 3)

-- The radial weight becomes the given integrability weight after including the Jacobian.
private lemma radial_majorant {ρ : ℝ → ℝ}
    (h : IntegrableOn (fun s => ρ s * min (s ^ 2) 1) (Ici (0 : ℝ))) :
    Integrable (fun y : V => ρ ‖y‖ / max (‖y‖ ^ 2) 1) := by
  apply (integrable_fun_norm_addHaar (E := V) volume (f := fun s => ρ s / max (s ^ 2) 1)).2
  refine (h.mono_set Ioi_subset_Ici_self).congr_fun ?_ measurableSet_Ioi
  intro s _
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
  rcases le_total (s ^ 2) 1 with hs | hs
  · simp [min_eq_left hs, max_eq_right hs, mul_comm]
  · rw [min_eq_right hs, max_eq_left hs, mul_one]
    rw [mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hs))]

-- Positive radii up to r have a uniformly bounded conversion from the weight to mass.
private lemma mass_integrable {ρ : ℝ → ℝ} (hm : Measurable (fun s : Ici (0 : ℝ) => ρ s))
    (h : IntegrableOn (fun s => ρ s * min (s ^ 2) 1) (Ici (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) : IntervalIntegrable (fun s => ρ s * s ^ 2) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
  have hs : Ioc 0 r ⊆ Ici (0 : ℝ) := fun _ hy => hy.1.le
  have hm' : Measurable (fun s : ℝ => ρ (max s 0)) :=
    hm.comp (show Measurable (fun s : ℝ => (⟨max s 0, le_max_right ..⟩ : Ici (0 : ℝ))) by
      fun_prop)
  refine ((h.mono_set hs).norm.const_mul (max 1 (r ^ 2))).mono' ?_ ?_
  · refine ((hm'.mul (measurable_id.pow_const 2)).aestronglyMeasurable.restrict).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hy
    simp [max_eq_left (hs hy : 0 ≤ s)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hy
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s),
      abs_of_nonneg (le_min (sq_nonneg s) zero_le_one)]
    rcases le_total (s ^ 2) 1 with hsmall | hlarge
    · rw [min_eq_left hsmall]
      exact le_mul_of_one_le_left (by positivity) (le_max_left ..)
    · rw [min_eq_right hlarge, mul_one, mul_comm (max ..)]
      gcongr
      exact (pow_le_pow_left₀ hy.1.le hy.2 2).trans (le_max_right ..)

-- The inverse-square singularity is integrable on three-dimensional balls.
private lemma local_inverse_square (x : V) (r : ℝ) :
    Integrable (fun y => (Metric.ball (0 : V) r).indicator (fun z => (‖z‖ ^ 2)⁻¹) (x - y)) := by
  apply (volume.measurePreserving_sub_left x).integrable_comp_of_integrable
    (g := (Metric.ball (0 : V) r).indicator (fun z => (‖z‖ ^ 2)⁻¹))
  apply (integrable_indicator_iff measurableSet_ball).2
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by norm_num)
  · filter_upwards with z
    simp [Real.rpow_neg (norm_nonneg _)]
  · fun_prop

-- Away from the singularity, the radial majorant controls the entire tail.
private lemma far_bound {R s d : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (hd : R / 2 ≤ d)
    (hsd : s ≤ R + d) : max (s ^ 2) 1 ≤ max 9 ((2 / R) ^ 2) * d ^ 2 := by
  have hd' : 0 < d := by linarith
  apply max_le
  · calc s ^ 2 ≤ (3 * d) ^ 2 := pow_le_pow_left₀ hs (by linarith) 2
         _ = 9 * d ^ 2 := by ring
         _ ≤ _ := by gcongr; exact le_max_left ..
  · have hone : 1 ≤ 2 / R * d := by rw [div_mul_eq_mul_div, le_div_iff₀ hR]; linarith
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
         _ ≤ (2 / R * d) ^ 2 := pow_le_pow_left₀ zero_le_one hone 2
         _ ≤ _ := by rw [mul_pow]; gcongr; exact le_max_right ..

-- The force without its gravitational constant.
private noncomputable def kernel (ρ : ℝ → ℝ) (x y : V) : V :=
  (ρ ‖y‖ / ‖x - y‖ ^ 3) • (x - y)

-- Use local boundedness only in the ball around the observation point; elsewhere use the weight.
private lemma kernel_integrable {ρ : ℝ → ℝ} (hm : Measurable (fun s : Ici (0 : ℝ) => ρ s))
    (hn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ ρ s)
    (hb : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (ρ '' Icc a b))
    (hi : IntegrableOn (fun s => ρ s * min (s ^ 2) 1) (Ici (0 : ℝ))) {x : V} (hx : x ≠ 0) :
    Integrable (kernel ρ x) := by
  let R := ‖x‖
  have hR : 0 < R := norm_pos_iff.mpr hx
  obtain ⟨B, hB⟩ := hb (R / 2) (2 * R) (by linarith) (by linarith)
  have hm' : Measurable (fun y : V => ρ ‖y‖) :=
    hm.comp (show Measurable (fun y : V => (⟨‖y‖, norm_nonneg _⟩ : Ici (0 : ℝ))) by fun_prop)
  refine (((local_inverse_square x (R / 2)).const_mul B).add
    ((radial_majorant hi).const_mul (max 9 ((2 / R) ^ 2)))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold kernel
    exact (hm'.div ((measurable_const.sub measurable_id).norm.pow_const 3)).smul
      (measurable_const.sub measurable_id)
  · filter_upwards [volume.ae_ne x] with y hy
    have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    have h₁ := norm_sub_norm_le x y
    have h₂ := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at h₂
    change R - ‖y‖ ≤ _ at h₁
    change ‖y‖ - R ≤ _ at h₂
    have hn' := hn ‖y‖ (norm_nonneg _)
    have hnorm : ‖kernel ρ x y‖ = ρ ‖y‖ / ‖x - y‖ ^ 2 := by
      rw [kernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn' (by positivity))]
      field_simp
    rw [hnorm]
    dsimp only [Pi.add_apply]
    by_cases hnear : ‖x - y‖ < R / 2
    · rw [indicator_of_mem (mem_ball_zero_iff.mpr hnear)]
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (le_max_of_le_left (by norm_num))
        (div_nonneg hn' (le_max_of_le_left (sq_nonneg _))))
      rw [div_eq_mul_inv]
      gcongr
      exact hB (mem_image_of_mem _ (show ‖y‖ ∈ Icc (R / 2) (2 * R) from ⟨by linarith, by linarith⟩))
    · rw [indicator_of_notMem (fun h => hnear (mem_ball_zero_iff.mp h)), mul_zero, zero_add]
      have hden : 0 < max (‖y‖ ^ 2) 1 := lt_max_of_lt_right zero_lt_one
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hden, mul_assoc, mul_comm (max 9 _),
        mul_assoc]
      rw [mul_comm (‖x - y‖ ^ 2) (max 9 _)]
      exact mul_le_mul_of_nonneg_left (far_bound hR (norm_nonneg y) (le_of_not_gt hnear)
        (by linarith)) hn'

-- Integrating the axial component on one shell gives two endpoint signs.
-- Equal radii form a null set in the subsequent radial integral.
private lemma shell_angle {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (hne : s ≠ R) :
    (∫ t in (0 : ℝ)..π, sin t * (R - s * cos t) /
      (√(R ^ 2 + s ^ 2 - 2 * R * s * cos t)) ^ 3) = if s < R then 2 / R ^ 2 else 0 := by
  let D (t : ℝ) := R ^ 2 + s ^ 2 - 2 * R * s * cos t
  have hD (t : ℝ) : 0 < D t := by
    dsimp [D]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
      mul_nonneg (by positivity : 0 ≤ 2 * R * s) (sub_nonneg.mpr (cos_le_one t))]
  let F (t : ℝ) := (s - R * cos t) / √(D t) / R ^ 2
  have hd (t : ℝ) : HasDerivAt F (sin t * (R - s * cos t) / (√(D t)) ^ 3) t := by
    have hdD := ((hasDerivAt_cos t).const_mul (2 * R * s)).const_sub (R ^ 2 + s ^ 2)
    have hnum := ((hasDerivAt_cos t).const_mul R).const_sub s
    have hroot := hdD.sqrt (hD t).ne'
    have ht := (hnum.div hroot (sqrt_pos.2 (hD t)).ne').div_const (R ^ 2)
    apply ht.congr_deriv
    change ((-(R * -sin t) * √(D t) - (s - R * cos t) *
      (-(2 * R * s * -sin t) / (2 * √(D t)))) / (√(D t)) ^ 2 / R ^ 2) = _
    field_simp [(sqrt_pos.2 (hD t)).ne', hR.ne']
    have hsq := sq_sqrt (hD t).le
    dsimp [D] at hsq ⊢
    linear_combination sin t * hsq
  have hi : Continuous (fun t => sin t * (R - s * cos t) / (√(D t)) ^ 3) := by
    apply Continuous.div
    · fun_prop
    · dsimp [D]; fun_prop
    · exact fun t => pow_ne_zero _ (sqrt_pos.2 (hD t)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.intervalIntegrable _ _)]
  simp only [F, D, cos_zero, cos_pi, mul_neg_one, sub_neg_eq_add, mul_one]
  rw [show R ^ 2 + s ^ 2 + 2 * R * s = (s + R) ^ 2 by ring,
    show R ^ 2 + s ^ 2 - 2 * R * s = (s - R) ^ 2 by ring,
    sqrt_sq (add_pos hs hR).le, sqrt_sq_eq_abs, div_self (add_pos hs hR).ne']
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h, abs_of_neg (sub_neg.mpr h)]
    field_simp [sub_ne_zero.mpr hne]
    ring
  · rw [ite_eq_right h.not_gt, abs_of_pos (sub_pos.mpr h), div_self (sub_ne_zero.mpr hne), sub_self]

-- The Cartesian product model used by the spherical-coordinate change of variables.
private noncomputable def cartesian : V ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans <|
      (MeasurableEquiv.refl ℝ).prodCongr <|
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans <|
          (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))

-- Cartesian coordinates carry Euclidean volume to the product of three Lebesgue measures.
private lemma cartesian_preserving : MeasurePreserving cartesian volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).trans <|
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans <|
      (MeasurePreserving.id volume).prod <|
        (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans <|
          (MeasurePreserving.id volume).prod (volume_preserving_piUnique (fun _ : Fin 1 => ℝ))

-- Radius, longitude and colatitude, respectively.
private noncomputable def point (s a t : ℝ) : V :=
  WithLp.toLp 2 ![s * sin t * cos a, s * sin t * sin a, s * cos t]

-- The open angular rectangle; omitting its boundary does not change volume.
private noncomputable def angles : Set (ℝ × ℝ) := Ioo 0 (2 * π) ×ˢ Ioo 0 π

-- Express the spherical change of variables in Euclidean rather than product coordinates.
private lemma spherical_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : V → E) :
    (∫ p in Ioi (0 : ℝ) ×ˢ angles, (p.1 ^ 2 * sin p.2.2) • f (point p.1 p.2.1 p.2.2)) =
      ∫ y, f y := by
  have hc (q : ℝ × ℝ × ℝ) : cartesian.symm q = WithLp.toLp 2 ![q.1, q.2.1, q.2.2] := by
    ext i; fin_cases i <;> rfl
  have hset : Ioi (0 : ℝ) ×ˢ angles = {p : ℝ × ℝ × ℝ |
      0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < 2 * π ∧ 0 < p.2.2 ∧ p.2.2 < π} := by
    ext p; simp [angles, and_assoc]
  rw [hset, ← cartesian_preserving.symm.integral_comp cartesian.symm.measurableEmbedding f]
  simpa only [Function.comp_def, hc, point] using
    MathlibExt.MeasureTheory.Geometry.SphericalCoordinatesWanted.integral_comp_spherical_symm
      (fun p => f (cartesian.symm p))

-- Recover integrability in spherical coordinates from the change-of-variables identity.
-- Pairing with the indicator of the unit ball gives a nonzero integral even when f has mean zero.
private lemma spherical_slices (f : V → ℝ) (hf : Integrable f) :
    (∫ y, f y) = ∫ s in Ioi (0 : ℝ), ∫ q in angles,
      (s ^ 2 * sin q.2) * f (point s q.1 q.2) := by
  let b := (Metric.ball (0 : V) 1).indicator (1 : V → ℝ)
  have hb : Integrable b := (integrable_indicator_iff measurableSet_ball).2 integrableOn_const
  have hbpos : 0 < ∫ y, b y := by
    rw [integral_indicator_one measurableSet_ball]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hpair := spherical_integral (fun y => (f y, b y))
  rw [integral_pair hf hb] at hpair
  have hp := Integrable.of_integral_ne_zero
    (hpair.trans_ne fun h => hbpos.ne' (congrArg Prod.snd h))
  rw [← spherical_integral f]
  exact setIntegral_prod _ hp.fst

-- Observation point on the polar axis.
private noncomputable def axis (R : ℝ) : V := EuclideanSpace.single 2 R

-- The norm and the axial coordinate of a spherical point do not depend on longitude.
private lemma point_norm {s : ℝ} (hs : 0 < s) (a t : ℝ) : ‖point s a t‖ = s := by
  apply (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ i : Fin 3, (![s * sin t * cos a, s * sin t * sin a, s * cos t] i) ^ 2 = s ^ 2
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero,
    add_zero]
  linear_combination s ^ 2 * sin t ^ 2 * sin_sq_add_cos_sq a + s ^ 2 * sin_sq_add_cos_sq t

-- Cosine rule for a source at colatitude t as seen from the axis.
private lemma axis_distance {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (a t : ℝ) :
    ‖axis R - point s a t‖ = √(R ^ 2 + s ^ 2 - 2 * R * s * cos t) := by
  rw [← sqrt_sq (norm_nonneg (axis R - point s a t)), norm_sub_pow_two_real, point_norm hs]
  congr 1
  simp only [axis, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hR,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]
  change R ^ 2 - 2 * (R * (s * cos t)) + s ^ 2 = _
  ring

-- For an axially symmetric integrand the longitude integration just contributes its length.
private lemma angular_integral (f : ℝ → ℝ) :
    (∫ q in angles, f q.2) = 2 * π * ∫ t in (0 : ℝ)..π, f t := by
  rw [angles, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_snd,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := π)),
    ← intervalIntegral.integral_of_le pi_pos.le]
  simp [measureReal_def, pi_pos.le]

-- A thin shell acts like a point at the origin if the observation point is outside it,
-- and contributes zero if the observation point is inside it.
private lemma shell_component (ρ : ℝ → ℝ) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (hne : s ≠ R) :
    (∫ q in angles, (s ^ 2 * sin q.2) * kernel ρ (axis R) (point s q.1 q.2) 2) =
      (4 * π / R ^ 2) * (Iio R).indicator (fun u => ρ u * u ^ 2) s := by
  let f (t : ℝ) := sin t * (R - s * cos t) / (√(R ^ 2 + s ^ 2 - 2 * R * s * cos t)) ^ 3
  have h (q : ℝ × ℝ) : (s ^ 2 * sin q.2) * kernel ρ (axis R) (point s q.1 q.2) 2 =
      (s ^ 2 * ρ s) * f q.2 := by
    simp only [kernel, PiLp.smul_apply, PiLp.sub_apply, point_norm hs, axis_distance hR hs]
    change _ * (_ * (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) R 2 - s * cos q.2)) = _
    simp only [PiLp.single_eq_same, f]
    ring
  simp_rw [h]
  rw [integral_const_mul, angular_integral, show (∫ t in (0 : ℝ)..π, f t) = _ from
    shell_angle hR hs hne]
  by_cases hlt : s < R
  · simp [indicator, hlt]; ring
  · simp [indicator, hlt]

-- Summing the shell components leaves precisely the enclosed mass.
private lemma axis_component (ρ : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hi : Integrable (kernel ρ (axis R))) :
    (∫ y, kernel ρ (axis R) y) 2 = (4 * π / R ^ 2) * ∫ s in (0 : ℝ)..R, ρ s * s ^ 2 := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj 2
  change L (∫ y, kernel ρ (axis R) y) = _
  rw [← L.integral_comp_comm hi, spherical_slices _ (L.integrable_comp hi)]
  calc
    _ = ∫ s in Ioi (0 : ℝ), (4 * π / R ^ 2) * (Iio R).indicator (fun u => ρ u * u ^ 2) s := by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards [volume.ae_ne R] with s hne hs
      exact shell_component ρ hR hs hne
    _ = _ := by
      rw [integral_const_mul, integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        show Iio R ∩ Ioi 0 = Ioo 0 R by ext; simp [and_comm],
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hR.le]

-- The kernel and its integral commute with orthogonal transformations.
private lemma kernel_map (ρ : ℝ → ℝ) (T : V ≃ₗᵢ[ℝ] V) (x y : V) :
    kernel ρ (T x) (T y) = T (kernel ρ x y) := by
  simp [kernel, ← map_sub]

-- Prior to integrating in the rotated frame, change variables by its volume-preserving isometry.
private lemma integral_kernel_map (ρ : ℝ → ℝ) (T : V ≃ₗᵢ[ℝ] V) (x : V) :
    (∫ y, kernel ρ (T x) y) = T (∫ y, kernel ρ x y) := by
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding (kernel ρ (T x))]
  simp_rw [kernel_map]
  exact T.toLinearIsometry.integral_comp_comm _

-- Reflection across the observation line forces the field to lie on that line.
-- Rotate the line to the polar axis to read its scalar coefficient from the shell integral.
private lemma integral_kernel (ρ : ℝ → ℝ) {x : V} (hx : x ≠ 0) (hi : Integrable (kernel ρ x)) :
    (∫ y, kernel ρ x y) = ((4 * π * ∫ s in (0 : ℝ)..‖x‖, ρ s * s ^ 2) / ‖x‖ ^ 3) • x := by
  let R := ‖x‖
  have hR : 0 < R := norm_pos_iff.mpr hx
  let S := ℝ ∙ x
  have href := integral_kernel_map ρ S.reflection x
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self x)] at href
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((S.reflection_eq_self_iff _).mp href.symm)
  let T := (ℝ ∙ (x - axis R))ᗮ.reflection
  have hT : T x = axis R := Submodule.reflection_sub (by simp [axis, R])
  have hi' : Integrable (kernel ρ (axis R)) := by
    apply (T.measurePreserving.integrable_comp_emb T.toHomeomorph.measurableEmbedding).mp
    have he : kernel ρ (axis R) ∘ T = fun y => T (kernel ρ x y) := by
      funext y; rw [← hT]; exact kernel_map ρ T x y
    rw [he]
    exact T.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi
  have h := axis_component ρ hR hi'
  rw [← hT, integral_kernel_map, ← hc, map_smul, hT] at h
  change c * (EuclideanSpace.single (2 : Fin 3) R 2) = _ at h
  rw [PiLp.single_eq_same] at h
  rw [← hc]
  congr 1
  change c = (4 * π * _) / R ^ 3
  apply (eq_div_iff (pow_ne_zero _ hR.ne')).2
  field_simp at h
  linarith only [h]

-- Apply the same field identity to the density restricted to strictly exterior radii.
private lemma exterior_integral (ρ : ℝ → ℝ) {x : V} (hx : x ≠ 0) (hi : Integrable (kernel ρ x)) :
    (∫ y in {y : V | ‖x‖ < ‖y‖}, kernel ρ x y) = 0 := by
  let A := {y : V | ‖x‖ < ‖y‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_norm
  let σ := (Ioi ‖x‖).indicator ρ
  have he : A.indicator (kernel ρ x) = kernel σ x := by
    funext y
    by_cases h : ‖x‖ < ‖y‖ <;> simp [A, σ, indicator, kernel, h]
  have hzero : (∫ s in (0 : ℝ)..‖x‖, σ s * s ^ 2) = 0 := by
    calc _ = ∫ _s in (0 : ℝ)..‖x‖, (0 : ℝ) := by
           apply intervalIntegral.integral_congr
           intro s hs
           rw [uIcc_of_le (norm_nonneg _)] at hs
           simp [σ, not_lt.mpr hs.2]
         _ = 0 := by simp
  rw [← integral_indicator hA, he, integral_kernel σ hx (he ▸ hi.indicator hA), hzero]
  simp

/-- Let `G > 0` and let the radial density `ρ` be measurable and nonnegative on `[0, ∞)`,
bounded on every compact subinterval of `(0, ∞)`, with
`∫₀∞ ρ(s) min(s², 1) ds < ∞`. Values of `ρ` at negative radii are unused.
Set `M r = 4 * π * ∫ s in 0..r, ρ s * s ^ 2`. This mass integral converges for every `r > 0`.
In Euclidean three-space with Lebesgue measure, the Newtonian field
`g x = (-G) • ∫ y, (ρ ‖y‖ / ‖x - y‖ ^ 3) • (x - y)` converges absolutely for `x ≠ 0` and equals
`(-(G * M ‖x‖ / ‖x‖ ^ 3)) • x`. It is radial and inward, allowing zero field, and the absolutely
convergent contribution from `‖y‖ > ‖x‖` vanishes. For `‖x‖ = r`, the circular speed
`v_c = √(r * ‖g x‖)` equals `√(G * M r / r)` and satisfies `v_c ^ 2 = G * M r / r`.

Source: J. Bovy, *Dynamics and Astrophysics of Galaxies*, Sections 2.2 (Newton's shell theorems)
and 2.4 (circular velocities of spherical potentials).
Bovy gives the shell law and circular-speed formulas. The source does not prove the
absolute-convergence statement under the weighted integrability hypothesis used here.

https://galaxiesbook.org/chapters/I-01.-Gravitation_2-Spherical-systems:-Newton's-shell-theorems.html
https://galaxiesbook.org/chapters/I-01.-Gravitation_4-Examples-of-spherical-potentials.html -/
public theorem sphericalMassDistribution_field_circularVelocity {G : ℝ} (hG : 0 < G)
    (ρ : ℝ → ℝ) (hρmeas : Measurable (fun s : Ici (0 : ℝ) => ρ s))
    (hρnonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ ρ s)
    (hρbounded : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (ρ '' Icc a b))
    (hρintegrable : IntegrableOn (fun s => ρ s * min (s ^ 2) 1) (Ici (0 : ℝ))) :
    let M : ℝ → ℝ := fun r => 4 * π * ∫ s in (0 : ℝ)..r, ρ s * s ^ 2
    let K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun x y => (ρ ‖y‖ / ‖x - y‖ ^ 3) • (x - y)
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      (-G) • ∫ y, K x y
    (∀ r : ℝ, 0 < r → IntervalIntegrable (fun s => ρ s * s ^ 2) volume 0 r ∧ 0 ≤ M r) ∧
    ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      Integrable (K x) ∧
      g x = (-(G * M ‖x‖ / ‖x‖ ^ 3)) • x ∧
      (∃ c : ℝ, 0 ≤ c ∧ g x = (-c) • x) ∧
      IntegrableOn (K x) {y | ‖x‖ < ‖y‖} ∧
      (-G) • (∫ y in {y : EuclideanSpace ℝ (Fin 3) | ‖x‖ < ‖y‖}, K x y) = 0 ∧
      ∀ r : ℝ, ‖x‖ = r →
        let v_c : ℝ := √(r * ‖g x‖)
        v_c = √(G * M r / r) ∧ v_c ^ 2 = G * M r / r := by
  intro M K g
  have hM (r : ℝ) (hr : 0 < r) : 0 ≤ M r := by
    apply mul_nonneg (by positivity : 0 ≤ 4 * π)
    exact intervalIntegral.integral_nonneg hr.le fun s hs =>
      mul_nonneg (hρnonneg s hs.1) (sq_nonneg s)
  refine ⟨fun r hr => ⟨mass_integrable hρmeas hρintegrable hr, hM r hr⟩, ?_⟩
  intro x hx
  have hi := kernel_integrable hρmeas hρnonneg hρbounded hρintegrable hx
  have hr := norm_pos_iff.mpr hx
  have hc : 0 ≤ G * M ‖x‖ / ‖x‖ ^ 3 := div_nonneg (mul_nonneg hG.le (hM _ hr)) (by positivity)
  have hg : g x = (-(G * M ‖x‖ / ‖x‖ ^ 3)) • x := by
    change (-G) • (∫ y, kernel ρ x y) = _
    rw [integral_kernel ρ hx hi, smul_smul]
    congr 1
    dsimp [M]
    ring
  refine ⟨hi, hg, ⟨_, hc, hg⟩, hi.integrableOn, ?_, ?_⟩
  · change (-G) • (∫ y in {y : V | ‖x‖ < ‖y‖}, kernel ρ x y) = 0
    rw [exterior_integral ρ hx hi, smul_zero]
  · rintro r rfl
    have hs : ‖x‖ * ‖g x‖ = G * M ‖x‖ / ‖x‖ := by
      rw [hg, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc]
      field_simp
    dsimp only
    rw [hs, sq_sqrt (div_nonneg (mul_nonneg hG.le (hM _ hr)) hr.le)]
    exact ⟨rfl, rfl⟩

end WantedExt.Physics
