/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CuspTiles

/-!
# The hyperbolic measure on the strip in coordinates

Mathlib's measure on the upper half-plane is the Lebesgue measure of `ℂ` with density `1 / y²`
(`UpperHalfPlane.volume_def`). On the strip `ModularGroup.strip = {0 ≤ re z < 1}` this file writes
it in the coordinates `z = x + iy`:

* `MetaMathlibExt.map_toRealProd_restrict_strip`: its image under `z ↦ (x, y)` is the Lebesgue
  measure on `[0, 1) × (0, ∞)` with density `y^{-2}`;
* `MetaMathlibExt.setLIntegral_strip_eq`, `MetaMathlibExt.setIntegral_strip_eq`:
  `∫_strip φ dμ = ∫_{y > 0} ∫_0^1 y^{-2} φ(x + iy) dx dy`, for measurable nonnegative and for
  integrable `φ`.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane MeasureTheory Set Complex
open scoped MatrixGroups

namespace MetaMathlibExt

/-- The coordinates `(x, y) = (re z, im z)` of a point `z` of the upper half-plane. -/
noncomputable def toRealProd (z : ℍ) : ℝ × ℝ := measurableEquivRealProd (z : ℂ)

/-- `z ↦ (re z, im z)` is a measurable embedding of the upper half-plane into `ℝ × ℝ`. -/
theorem measurableEmbedding_toRealProd : MeasurableEmbedding toRealProd :=
  measurableEquivRealProd.measurableEmbedding.comp measurableEmbedding_coe

-- The density `(1 / ‖y‖₊)²` of the hyperbolic measure is `y^{-2}` for `y > 0`, in `[0, ∞]`.
private theorem nnnorm_inv_sq_eq {y : ℝ} (hy : 0 < y) :
    (((1 / ‖y‖₊) ^ 2 : NNReal) : ENNReal) = ENNReal.ofReal (y ^ (-2 : ℝ)) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  push_cast
  rw [Real.norm_of_nonneg hy.le, Real.rpow_neg hy.le, Real.rpow_two, one_div, inv_pow]

/-- **The hyperbolic measure on the strip in coordinates.** The image of the hyperbolic measure
`dμ = dx dy / y²` of the upper half-plane, restricted to the strip `0 ≤ re z < 1`, under
`z ↦ (x, y)` is the Lebesgue measure on `[0, 1) × (0, ∞)` with density `y^{-2}`. -/
theorem map_toRealProd_restrict_strip :
    Measure.map toRealProd (volume.restrict ModularGroup.strip) =
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
        fun p => ENNReal.ofReal (p.2 ^ (-2 : ℝ)) := by
  ext t ht
  have hS : MeasurableSet (t ∩ Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
    ht.inter (measurableSet_Ico.prod measurableSet_Ioi)
  rw [Measure.map_apply measurableEmbedding_toRealProd.measurable ht,
    Measure.restrict_apply (measurableEmbedding_toRealProd.measurable ht),
    volume_eq_lintegral, withDensity_apply _ ht, Measure.prod_restrict, ← Measure.volume_eq_prod,
    Measure.restrict_restrict ht]
  have himg : ((↑) : ℍ → ℂ) '' (toRealProd ⁻¹' t ∩ ModularGroup.strip) =
      measurableEquivRealProd ⁻¹' (t ∩ Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
    ext w
    simp only [mem_image, mem_inter_iff, mem_preimage, toRealProd, ModularGroup.strip,
      mem_ofPred_eq,
      measurableEquivRealProd_apply, mem_prod, mem_Ico, mem_Ioi]
    constructor
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1, ⟨h2, h3⟩, z.im_pos⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ⟨⟨w, h4⟩, ⟨h1, h2, h3⟩, rfl⟩
  rw [himg]
  have := (Complex.volume_preserving_equiv_real_prod).setLIntegral_comp_preimage_emb
    measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => (((1 / ‖p.2‖₊) ^ 2 : NNReal) : ENNReal)) (t ∩ Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))
  simp only [measurableEquivRealProd_apply] at this
  rw [this]
  refine setLIntegral_congr_fun hS fun p hp => ?_
  exact nnnorm_inv_sq_eq hp.2.2

-- `x + iy = z` for `(x, y) = toRealProd z`: Mathlib's `UpperHalfPlane.re_add_im` in coordinates.
private theorem toRealProd_symm (z : ℍ) :
    (((toRealProd z).1 : ℂ) + (toRealProd z).2 * Complex.I) = (z : ℂ) :=
  UpperHalfPlane.re_add_im z

/-- **Integrals over the strip in coordinates, nonnegative functions.** For a measurable
`φ : ℂ → [0, ∞]`, `∫_strip φ dμ = ∫_{y > 0} ∫_{0 ≤ x < 1} y^{-2} φ(x + iy) dx dy`, by Tonelli's
theorem. -/
theorem setLIntegral_strip_eq {φ : ℂ → ENNReal} (hφ : Measurable φ) :
    ∫⁻ z in ModularGroup.strip, φ z =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ico (0 : ℝ) 1,
        ENNReal.ofReal (y ^ (-2 : ℝ)) * φ (x + y * Complex.I) := by
  have hm : Measurable fun p : ℝ × ℝ => φ ((p.1 : ℂ) + p.2 * Complex.I) :=
    hφ.comp (by fun_prop)
  calc ∫⁻ z in ModularGroup.strip, φ z
      = ∫⁻ z in ModularGroup.strip,
          (fun p : ℝ × ℝ => φ ((p.1 : ℂ) + p.2 * Complex.I)) (toRealProd z) := by
        simp only [toRealProd_symm]
    _ = ∫⁻ p, φ ((p.1 : ℂ) + p.2 * Complex.I) ∂(Measure.map toRealProd
          (volume.restrict ModularGroup.strip)) := by
        rw [measurableEmbedding_toRealProd.lintegral_map]
    _ = _ := by
        rw [map_toRealProd_restrict_strip,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm,
          lintegral_prod_symm _ ((by fun_prop : Measurable fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.2 ^ (-2 : ℝ))).mul hm).aemeasurable]
        rfl

/-- **Integrals over the strip in coordinates.** For a real normed space `E` and `φ : ℂ → E`
integrable on the strip for the hyperbolic measure,
`∫_strip φ dμ = ∫_{y > 0} ∫_{0 ≤ x < 1} y^{-2} φ(x + iy) dx dy`, by Fubini's theorem. -/
theorem setIntegral_strip_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℂ → E}
    (hφ : IntegrableOn (fun z : ℍ => φ z) ModularGroup.strip) :
    ∫ z in ModularGroup.strip, φ z =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1, (y ^ (-2 : ℝ)) • φ (x + y * Complex.I) := by
  set ψ : ℝ × ℝ → E := fun p => φ ((p.1 : ℂ) + p.2 * Complex.I)
  have hdens : (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (-2 : ℝ))) =
      fun p => ((Real.toNNReal (p.2 ^ (-2 : ℝ)) : NNReal) : ENNReal) := rfl
  have hint : Integrable ψ (Measure.map toRealProd (volume.restrict ModularGroup.strip)) := by
    rw [measurableEmbedding_toRealProd.integrable_map_iff]
    refine hφ.congr_fun (fun z _ => ?_) ModularGroup.measurableSet_strip
    simp only [ψ, Function.comp, toRealProd_symm]
  rw [map_toRealProd_restrict_strip, hdens,
    integrable_withDensity_iff_integrable_smul (by fun_prop)] at hint
  calc ∫ z in ModularGroup.strip, φ z
      = ∫ z in ModularGroup.strip, ψ (toRealProd z) := by
        simp only [ψ, toRealProd_symm]
    _ = ∫ p, ψ p ∂(Measure.map toRealProd (volume.restrict ModularGroup.strip)) :=
        (measurableEmbedding_toRealProd.integral_map _).symm
    _ = _ := by
        rw [map_toRealProd_restrict_strip, hdens,
          integral_withDensity_eq_integral_smul (by fun_prop),
          integral_prod_symm _ hint]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [ψ]
        rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_nonneg (le_of_lt hy) _)]

/-- `setLIntegral_strip_eq` with the inner integral over `0 < x ≤ 1`. -/
theorem setLIntegral_strip_eq_Ioc {φ : ℂ → ENNReal} (hφ : Measurable φ) :
    ∫⁻ z in ModularGroup.strip, φ z =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (y ^ (-2 : ℝ)) * φ (x + y * Complex.I) := by
  rw [setLIntegral_strip_eq hφ]
  refine lintegral_congr fun y => ?_
  -- `0 ≤ x < 1` and `0 < x ≤ 1` differ by a null set
  exact setLIntegral_congr Ico_ae_eq_Ioc

/-- `setIntegral_strip_eq` with the inner integral written as the interval integral over `[0, 1]`.
-/
theorem setIntegral_strip_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℂ → E} (hφ : IntegrableOn (fun z : ℍ => φ z) ModularGroup.strip) :
    ∫ z in ModularGroup.strip, φ z =
      ∫ y in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..1, (y ^ (-2 : ℝ)) • φ (x + y * Complex.I) := by
  rw [setIntegral_strip_eq hφ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_set Ico_ae_eq_Ioc

end MetaMathlibExt

end
