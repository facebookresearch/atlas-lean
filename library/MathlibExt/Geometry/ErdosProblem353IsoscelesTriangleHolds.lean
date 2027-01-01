/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/353.lean` (the definitions `isoscelesTriangle` and `conjecture`
and the two theorem statements):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import MathlibExt.Geometry.TwoD
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea
import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace


/-!
# Isosceles triangles and trapezoids of area one

Every measurable subset of the Euclidean plane of infinite measure contains the vertices
of an isosceles triangle of area one. The proof takes a compact subset of positive measure
and rotates points around a distant point by an angle depending on their distance from it.
Generalized polar coordinates show that this map preserves measure. Its displacement tends
to zero as the center recedes, giving an overlap with the compact subset.

Fubini's theorem gives a single such triangle with a positive-measure set of translates
in the given set. By Steinhaus, two of these translates differ by a short vector parallel
to the base. Keeping one equal side of each triangle as a diagonal gives an isosceles
trapezoid. Its two triangles along the first diagonal have areas `1 - t` and `t`, where
`t` is the fraction of the base length by which we translated.

Sources:
- J. Koizumi, Isosceles trapezoids of unit area with vertices in sets of infinite planar measure,
  Proc. Amer. Math. Soc. 153 (2025), 4753–4758, Theorem 1. https://arxiv.org/abs/2501.01914
- T. F. Bloom, Erdős Problems, Problem #353. https://www.erdosproblems.com/353

Source record `FC-ErdosProblem353`, ported from FormalConjectures `ErdosProblems/353.lean`.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory
open scoped EuclideanSpace

namespace MathlibExt.Geometry.ErdosProblem353Wanted

open Metric Set
open scoped Pointwise Topology

/-- Infinite-measure sets contain area-1 isosceles triangles. -/
def isoscelesTriangle : Prop :=
  ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      IsIsosceles a b c ∧
      volume (convexHull ℝ {a, b, c}) = 1

/-- Infinite-measure sets contain area-1 isosceles trapezoids. -/
def conjecture : Prop :=
  ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
      IsIsoscelesTrapezoid a b c d ∧
      volume (convexHull ℝ {a, b, c, d}) = 1

local notation "planeO" => (positiveOrientation : Orientation ℝ ℝ² (Fin 2))
private noncomputable def sphereEquiv (f : ℝ² ≃ₗᵢ[ℝ] ℝ²) :
    sphere (0 : ℝ²) 1 ≃ₜ sphere (0 : ℝ²) 1 where
  toFun x := ⟨f x, by simpa only [Metric.mem_sphere, dist_zero_right, f.norm_map] using x.property⟩
  invFun x := ⟨f.symm x, by
    simpa only [Metric.mem_sphere, dist_zero_right, f.symm.norm_map] using x.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _
private lemma sphereEquiv_preserving (f : ℝ² ≃ₗᵢ[ℝ] ℝ²) :
    MeasurePreserving (sphereEquiv f) volume.toSphere volume.toSphere := by
  refine ⟨(sphereEquiv f).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereEquiv f).measurable hs,
    Measure.toSphere_apply' _ ((sphereEquiv f).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hcone : f ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) =
      Ioo (0 : ℝ) 1 • ((↑) '' ((sphereEquiv f) ⁻¹' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, he⟩
      refine ⟨r, hr, f.symm u, ⟨(sphereEquiv f).symm u, ?_, rfl⟩, ?_⟩
      · change sphereEquiv f ((sphereEquiv f).symm u) ∈ s
        simpa using hu
      · simpa using congrArg f.symm he
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, f u, ⟨sphereEquiv f u, hu, rfl⟩, ?_⟩
      exact (f.map_smul r u).symm
  rw [← hcone]
  calc
    volume (f ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s))) =
        Measure.map f volume (Ioo (0 : ℝ) 1 • ((↑) '' s)) :=
      (f.toHomeomorph.measurableEmbedding.map_apply _ _).symm
    _ = _ := by rw [f.measurePreserving.map_eq]
private noncomputable def twist (θ : ℝ → ℝ) (x : ℝ²) : ℝ² :=
  (planeO).rotation (θ ‖x‖) x
private lemma twist_norm (θ : ℝ → ℝ) (x : ℝ²) : ‖twist θ x‖ = ‖x‖ :=
  ((planeO).rotation (θ ‖x‖)).norm_map x
private lemma twist_measurable (θ : ℝ → ℝ) (hθ : Measurable θ) : Measurable (twist θ) := by
  change Measurable fun x : ℝ² ↦ Real.cos (θ ‖x‖) • x +
    Real.sin (θ ‖x‖) • (planeO).rightAngleRotation x
  exact ((Real.continuous_cos.measurable.comp (hθ.comp measurable_norm)).smul measurable_id).add
    ((Real.continuous_sin.measurable.comp (hθ.comp measurable_norm)).smul
      (planeO).rightAngleRotation.continuous.measurable)
private noncomputable def twistEquiv (θ : ℝ → ℝ) (hθ : Measurable θ) : ℝ² ≃ᵐ ℝ² where
  toFun := twist θ
  invFun := twist (fun r ↦ -θ r)
  left_inv x := by
    rw [twist, twist_norm]
    rw [Real.Angle.coe_neg, ← Orientation.rotation_symm]
    exact ((planeO).rotation (θ ‖x‖)).symm_apply_apply x
  right_inv x := by
    rw [twist, twist_norm]
    change (planeO).rotation (θ ‖x‖) ((planeO).rotation ((-θ ‖x‖ : ℝ) : Real.Angle) x) = x
    rw [Real.Angle.coe_neg, ← Orientation.rotation_symm]
    exact ((planeO).rotation (θ ‖x‖)).apply_symm_apply x
  measurable_toFun := twist_measurable θ hθ
  measurable_invFun := twist_measurable (fun r : ℝ ↦ -θ r) (measurable_neg.comp hθ)
private lemma twist_preserving (θ : ℝ → ℝ) (hθ : Measurable θ) :
    MeasurePreserving (twist θ) := by
  let S := sphere (0 : ℝ²) 1
  let R := Ioi (0 : ℝ)
  let μ := (volume : Measure ℝ²).toSphere
  let ν := Measure.volumeIoiPow (Module.finrank ℝ ℝ² - 1)
  let P := homeomorphUnitSphereProd ℝ²
  let F : S × R → S × R := fun p ↦ (sphereEquiv ((planeO).rotation (θ p.2)) p.1, p.2)
  have hgm : Measurable fun p : R × S ↦ sphereEquiv ((planeO).rotation (θ p.1)) p.2 := by
    refine Measurable.subtype_mk ?_
    change Measurable fun p : R × S ↦ Real.cos (θ p.1) • (p.2 : ℝ²) +
      Real.sin (θ p.1) • (planeO).rightAngleRotation (p.2 : ℝ²)
    have hr : Measurable fun p : R × S ↦ θ p.1 :=
      hθ.comp (measurable_subtype_coe.comp measurable_fst)
    have hu : Measurable fun p : R × S ↦ (p.2 : ℝ²) :=
      measurable_subtype_coe.comp measurable_snd
    exact ((Real.continuous_cos.measurable.comp hr).smul hu).add
      ((Real.continuous_sin.measurable.comp hr).smul
        ((planeO).rightAngleRotation.continuous.measurable.comp hu))
  have hskew : MeasurePreserving
      (fun p : R × S ↦ (p.1, sphereEquiv ((planeO).rotation (θ p.1)) p.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hgm (Filter.Eventually.of_forall fun r ↦
      (sphereEquiv_preserving ((planeO).rotation (θ r))).map_eq)
  have hF : MeasurePreserving F (μ.prod ν) (μ.prod ν) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).comp
      (hskew.comp (Measure.measurePreserving_swap (μ := μ) (ν := ν)))
  have hP : MeasurePreserving P (volume.comap ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²)) (μ.prod ν) :=
    Measure.measurePreserving_homeomorphUnitSphereProd volume
  have hPi := MeasurePreserving.symm P.toMeasurableEquiv hP
  have hcoe : MeasurePreserving ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²)
      (volume.comap ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²)) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe (measurableSet_singleton 0).compl,
      restrict_compl_singleton]
  have hl := hcoe.comp (hPi.comp (hF.comp hP))
  have heq : ((↑) ∘ P.symm ∘ F ∘ P) = twist θ ∘ ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²) := by
    funext x
    simp only [Function.comp_apply, P, F, homeomorphUnitSphereProd_symm_apply_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    change ‖(x : ℝ²)‖ • (planeO).rotation (θ ‖(x : ℝ²)‖)
      (((homeomorphUnitSphereProd ℝ²) x).1 : ℝ²) = twist θ (x : ℝ²)
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    change ‖(x : ℝ²)‖ • (planeO).rotation (θ ‖(x : ℝ²)‖)
      (‖(x : ℝ²)‖⁻¹ • (x : ℝ²)) = twist θ (x : ℝ²)
    rw [map_smul, smul_smul, mul_inv_cancel₀, one_smul]
    · rfl
    · exact norm_ne_zero_iff.mpr (by simpa only [mem_compl_iff, mem_singleton_iff] using x.property)
  change MeasurePreserving (((↑) : ({0}ᶜ : Set ℝ²) → ℝ²) ∘ P.symm ∘ F ∘ P)
    (volume.comap ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²)) volume at hl
  rw [heq] at hl
  refine ⟨twist_measurable θ hθ, ?_⟩
  calc
    Measure.map (twist θ) volume = Measure.map (twist θ)
        (Measure.map ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²) (volume.comap ((↑) : ({0}ᶜ : Set ℝ²) → ℝ²))) :=
      congrArg (Measure.map (twist θ)) hcoe.map_eq.symm
    _ = _ := by rw [Measure.map_map (twist_measurable θ hθ) measurable_subtype_coe]; exact hl.map_eq
private noncomputable def unitAreaAngle (r : ℝ) : ℝ := Real.arcsin (2 / r ^ 2)
private lemma unitAreaAngle_measurable : Measurable unitAreaAngle :=
  Real.continuous_arcsin.measurable.comp (measurable_const.div (measurable_id.pow_const 2))
private lemma unitAreaAngle_sin (r : ℝ) (hr : 2 ≤ r ^ 2) :
    Real.sin (unitAreaAngle r) = 2 / r ^ 2 := by
  have hpos : 0 < r ^ 2 := by linarith
  exact Real.sin_arcsin (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
    ((div_le_one hpos).2 hr)
private noncomputable def areaTwist (c x : ℝ²) : ℝ² := c + twist unitAreaAngle (x - c)
private lemma areaTwist_preserving (c : ℝ²) : MeasurePreserving (areaTwist c) := by
  change MeasurePreserving ((fun x : ℝ² ↦ c + x) ∘ twist unitAreaAngle ∘ (fun x : ℝ² ↦ x - c))
  exact (measurePreserving_add_left volume c).comp
    ((twist_preserving unitAreaAngle unitAreaAngle_measurable).comp
      (by simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-c)))
private lemma areaTwist_dist (c x : ℝ²) : dist (areaTwist c x) c = dist x c := by
  simp only [dist_eq_norm_sub, areaTwist, add_sub_cancel_left, twist_norm]
private lemma areaTwist_displacement (c x : ℝ²) (hr : 2 ≤ ‖x - c‖ ^ 2) :
    dist (areaTwist c x) x ≤ 4 / ‖x - c‖ := by
  let r := ‖x - c‖
  let θ := unitAreaAngle r
  have hrpos : 0 < r := by
    have hnonneg : 0 ≤ r := norm_nonneg _
    nlinarith
  have hsin : Real.sin θ = 2 / r ^ 2 := unitAreaAngle_sin r hr
  have hsinpos : 0 ≤ Real.sin θ := by rw [hsin]; positivity
  have hcos : 0 ≤ Real.cos θ := Real.cos_arcsin_nonneg _
  have hdiff : 1 - Real.cos θ ≤ Real.sin θ := by
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg hcos hsinpos]
  have heq : areaTwist c x - x =
      (Real.cos θ - 1) • (x - c) + Real.sin θ • (planeO).rightAngleRotation (x - c) := by
    simp only [areaTwist, twist, Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    dsimp [θ, r]
    module
  calc
    dist (areaTwist c x) x = ‖areaTwist c x - x‖ := dist_eq_norm_sub _ _
    _ ≤ ‖(Real.cos θ - 1) • (x - c)‖ +
        ‖Real.sin θ • (planeO).rightAngleRotation (x - c)‖ := by rw [heq]; exact norm_add_le _ _
    _ = (1 - Real.cos θ) * r + Real.sin θ * r := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one θ)), abs_of_nonneg hsinpos,
        LinearIsometryEquiv.norm_map]
      dsimp [r]
      ring
    _ ≤ 2 * Real.sin θ * r := by nlinarith
    _ = 4 / r := by rw [hsin]; field_simp; ring
private lemma volume_triangle_eq_abs_oriented (a b c : ℝ²) :
    (volume (convexHull ℝ ({a, b, c} : Set ℝ²))).toReal = |orientedTriangleArea a b c| := by
  have hdet : (b - a).ofLp 0 * (c - a).ofLp 1 - (b - a).ofLp 1 * (c - a).ofLp 0 =
      Matrix.det !![a 0, b 0, c 0; a 1, b 1, c 1; 1, 1, 1] := by
    simp [Matrix.det_fin_three, PiLp.sub_apply]
    ring
  rw [toReal_volume_convexHull_triangle, orientedTriangleArea_eq_det, abs_div, hdet]
  norm_num

private lemma areaTwist_oriented (c x : ℝ²) (hr : 2 ≤ ‖x - c‖ ^ 2) :
    orientedTriangleArea x (areaTwist c x) c = 1 := by
  have hsin := unitAreaAngle_sin ‖x - c‖ hr
  simp only [orientedTriangleArea, vsub_eq_sub, areaTwist, add_sub_cancel_left, twist,
    Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
    map_add, map_smul, smul_eq_mul,
    Orientation.areaForm_apply_self, Orientation.areaForm_rightAngleRotation_right,
    real_inner_self_eq_norm_sq, mul_zero, zero_add]
  rw [hsin]
  have hpos : 0 < ‖x - c‖ ^ 2 := by linarith
  have hn : ‖x - c‖ ≠ 0 := by intro h; simp [h] at hpos
  field_simp [hn]

private lemma areaTwist_embedding (c : ℝ²) : MeasurableEmbedding (areaTwist c) := by
  have h := (Homeomorph.addLeft c).measurableEmbedding.comp
    ((twistEquiv unitAreaAngle unitAreaAngle_measurable).measurableEmbedding.comp
      (Homeomorph.addRight (-c)).measurableEmbedding)
  convert h using 1
  funext x
  change c + twist unitAreaAngle (x - c) = c + twist unitAreaAngle (x + -c)
  rw [sub_eq_add_neg]

-- A single pair of displacement vectors works for a positive-measure set of centers.
-- Otherwise Fubini makes the overlap null at almost every center, contradicting the
-- compact-set argument even after the exceptional translations are removed.
private lemma many_translates {A : Set ℝ²} (hA : MeasurableSet A) (hvol : volume A = ⊤) :
    ∃ v : ℝ², 2 ≤ ‖v‖ ^ 2 ∧
      0 < volume {c : ℝ² | c ∈ A ∧ c + v ∈ A ∧ c + twist unitAreaAngle v ∈ A} := by
  by_contra! h
  let fits (v c : ℝ²) := 2 ≤ ‖v‖ ^ 2 ∧ c ∈ A ∧ c + v ∈ A ∧ c + twist unitAreaAngle v ∈ A
  have hm : MeasurableSet {p : ℝ² × ℝ² | ¬ fits p.1 p.2} := by
    change MeasurableSet {p : ℝ² × ℝ² | fits p.1 p.2}ᶜ
    apply MeasurableSet.compl
    exact (measurableSet_le measurable_const (measurable_fst.norm.pow_const 2)).inter
      ((hA.preimage measurable_snd).inter
        ((hA.preimage (measurable_snd.add measurable_fst)).inter
          (hA.preimage (measurable_snd.add
            ((twist_measurable _ unitAreaAngle_measurable).comp measurable_fst)))))
  have hae : ∀ᵐ c : ℝ² ∂volume, ∀ᵐ v : ℝ² ∂volume, ¬ fits v c := by
    apply (Measure.ae_ae_comm (p := fun v c ↦ ¬ fits v c) hm).mp
    refine Filter.Eventually.of_forall fun v ↦ ?_
    rw [ae_iff]
    simp only [not_not]
    by_cases hv : 2 ≤ ‖v‖ ^ 2
    · simpa only [fits, hv, true_and] using nonpos_iff_eq_zero.mp (h v hv)
    · simp [fits, hv]
  let N := {c : ℝ² | ¬ (∀ᵐ v : ℝ² ∂volume, ¬ fits v c)}
  have hlarge : volume (A \ N) = ⊤ := (measure_sdiff_null (ae_iff.mp hae)).trans hvol
  obtain ⟨K, hKA, hKc, hKpos⟩ := hA.exists_lt_isCompact
    (by rw [hvol]; exact ENNReal.zero_lt_top)
  obtain ⟨U, hKU, hUo, hUvol⟩ := K.exists_isOpen_lt_add (μ := volume)
    hKc.measure_lt_top.ne hKpos.ne'
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_thickening_subset_open hUo hKU
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  have hnb : ¬ Bornology.IsBounded (A \ N) := by
    intro hb
    exact (hb.measure_lt_top (μ := volume)).ne hlarge
  obtain ⟨c, ⟨hcA, hcN⟩, hc⟩ : ∃ c ∈ A \ N, M + 4 / δ + 2 < ‖c‖ := by
    by_contra! h
    exact hnb (isBounded_iff_forall_norm_le.mpr ⟨M + 4 / δ + 2, h⟩)
  have hfar (x : ℝ²) (hx : x ∈ K) : 4 / δ + 2 < ‖x - c‖ := by
    have hnorm : ‖c‖ ≤ ‖x - c‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (c - x) x
    linarith [hM x hx]
  have hsq (x : ℝ²) (hx : x ∈ K) : 2 ≤ ‖x - c‖ ^ 2 := by
    have hdiv : 0 < 4 / δ := by positivity
    nlinarith [hfar x hx]
  have hTU : areaTwist c '' K ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    apply hδU
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x, hx, ?_⟩
    have hr : 0 < ‖x - c‖ := by linarith [hfar x hx, show 0 < 4 / δ by positivity]
    have hsmall : 4 / ‖x - c‖ < δ := by
      apply (div_lt_iff₀ hr).2
      have h := (div_lt_iff₀ hδ).1 (show 4 / δ < ‖x - c‖ by linarith [hfar x hx])
      linarith
    exact (areaTwist_displacement c x (hsq x hx)).trans_lt hsmall
  have hnull : volume {v : ℝ² | fits v c} = 0 := by
    have hgood : ∀ᵐ v : ℝ² ∂volume, ¬ fits v c := not_not.mp hcN
    simpa only [ae_iff, not_not] using hgood
  let L := K \ (fun x : ℝ² ↦ x + -c) ⁻¹' {v | fits v c}
  have hL : volume L = volume K :=
    measure_sdiff_null ((measure_preimage_add_right volume (-c) _).trans hnull)
  have hmeasure : volume (areaTwist c '' L) = volume K := by
    rw [← hL]
    symm
    simpa only [Set.preimage_image_eq _ (areaTwist_embedding c).injective] using
      (areaTwist_preserving c).measure_preimage_emb (areaTwist_embedding c) (areaTwist c '' L)
  have hLU : areaTwist c '' L ⊆ U := (image_mono sdiff_subset).trans hTU
  obtain ⟨y, ⟨x, ⟨hxK, hx⟩, rfl⟩, hyK⟩ := nonempty_inter_of_measure_lt_add volume
    hKc.isClosed.measurableSet hLU hKU (by rwa [hmeasure])
  apply hx
  change fits (x + -c) c
  rw [← sub_eq_add_neg]
  exact ⟨hsq x hxK, hcA, by simpa using hKA hxK, hKA hyK⟩

/--
Resolved true: Every formalized target is proved. Koizumi (arXiv:2501.01914, Proc. Amer. Math.
Soc.) proved that every measurable planar set of infinite measure contains the vertices of an
isosceles trapezoid, an isosceles triangle, and a right-angled triangle of area 1; Kovač and
Predojević (arXiv:2412.11725) proved the cyclic-quadrilateral case. Their negative answer for
convex polygons with congruent sides concerns a source variant that is not formalized here
(erdosproblems.com/353, checked 2026-10-22: proved (Lean)). This target holds: Koizumi
(arXiv:2501.01914) gives the affirmative answer for isosceles triangles: such a set contains the
vertices of an isosceles triangle of area 1. Source: Junnosuke Koizumi, Isosceles trapezoids of
unit area with vertices in sets of infinite planar measure, arXiv:2501.01914 (trapezoid,
isosceles-triangle, and right-triangle parts), Proc. Amer. Math. Soc. 153 (2025), 4753–4758,
https://arxiv.org/abs/2501.01914; Kovač–Predojević [KoPr24], Polygons of unit area with vertices
in sets of infinite planar measure, arXiv:2412.11725 (cyclic-quadrilateral positive and
congruent-sides negative parts), https://arxiv.org/abs/2412.11725. Moved from
`OpenConjectures/Geometry/ErdosProblem353`.
-/
public theorem isoscelesTriangle_holds : isoscelesTriangle := by
  intro A hA hvol
  obtain ⟨v, hv, hpos⟩ := many_translates hA hvol
  obtain ⟨c, hc, hx, hy⟩ := nonempty_of_measure_ne_zero hpos.ne'
  let x := c + v
  have hy' : areaTwist c x ∈ A := by simpa only [areaTwist, x, add_sub_cancel_left] using hy
  refine ⟨x, hx, areaTwist c x, hy', c, hc, Or.inr (Or.inl ?_), ?_⟩
  · rw [areaTwist_dist, dist_comm c x]
  · apply (ENNReal.toReal_eq_one_iff _).mp
    rw [volume_triangle_eq_abs_oriented, areaTwist_oriented, abs_one]
    simpa only [x, add_sub_cancel_left] using hv

private lemma sign_of_area_pos {a b c : ℝ²} (h : 0 < orientedTriangleArea a b c) :
    (∡ a b c).sign = -1 := by
  rw [← oangle_rotate_sign a b c, ← Real.Angle.toReal_neg_iff_sign_neg,
    EuclideanGeometry.oangle, Orientation.oangle, Complex.arg_coe_angle_toReal_eq_arg,
    Complex.arg_neg_iff, Orientation.kahler_apply_apply]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.smul_im, Complex.I_im,
    smul_eq_mul, mul_one, zero_add]
  rw [Orientation.areaForm_swap]
  unfold orientedTriangleArea at h
  linarith

-- The diagonal `ac` cuts the quadrilateral into two triangles. For a point of the
-- join of the diagonals, split its endpoint on `db` at the crossing point.
private lemma split_at_crossing {a b c d p : ℝ²} (hp : p ∈ segment ℝ a c)
    (hp' : p ∈ range (AffineMap.lineMap d b : ℝ → ℝ²)) :
    convexHull ℝ ({a, b, c, d} : Set ℝ²) =
      convexHull ℝ ({a, b, c} : Set ℝ²) ∪ convexHull ℝ ({a, d, c} : Set ℝ²) := by
  refine Subset.antisymm ?_ (union_subset (convexHull_mono (by grind))
    (convexHull_mono (by grind)))
  rw [show ({a, b, c, d} : Set ℝ²) = {a, c, d, b} by ext; simp; tauto, ← convexJoin_segments]
  intro z hz
  obtain ⟨x, hx, y, hy, hz⟩ := mem_convexJoin.mp hz
  have hseg (u : ℝ²) : segment ℝ a c ⊆ convexHull ℝ ({a, u, c} : Set ℝ²) :=
    segment_subset_convexHull (by simp) (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := subset_convexHull ℝ _ (by simp)
  have hd : d ∈ convexHull ℝ ({a, d, c} : Set ℝ²) := subset_convexHull ℝ _ (by simp)
  suffices y ∈ convexHull ℝ ({a, b, c} : Set ℝ²) ∪ convexHull ℝ ({a, d, c} : Set ℝ²) by
    exact this.imp (fun h ↦ (convex_convexHull _ _).segment_subset (hseg b hx) h hz)
      (fun h ↦ (convex_convexHull _ _).segment_subset (hseg d hx) h hz)
  rw [← insert_endpoints_openSegment] at hy
  rcases hy with rfl | rfl | hy
  · exact Or.inr hd
  · exact Or.inl hb
  rcases openSegment_subset_union d b hp' hy with rfl | hy | hy
  · exact Or.inl (hseg b hp)
  · exact Or.inr ((convex_convexHull _ _).openSegment_subset hd (hseg d hp) hy)
  · exact Or.inl ((convex_convexHull _ _).openSegment_subset (hseg b hp) hb hy)

-- Opposite signs put the two triangles in opposite closed half-planes. Their
-- intersection on the separating line has zero area.
private lemma diagonal_null {a b c d : ℝ²} (hb : 0 < orientedTriangleArea a b c)
    (hd : orientedTriangleArea a d c < 0) :
    volume (convexHull ℝ ({a, b, c} : Set ℝ²) ∩ convexHull ℝ ({a, d, c} : Set ℝ²)) = 0 := by
  let f := (planeO).areaForm (a - c)
  have ha : f a = f c := by
    rw [← sub_eq_zero, ← map_sub]
    exact Orientation.areaForm_apply_self _ _
  change 0 < f (b - c) / 2 at hb
  change f (d - c) / 2 < 0 at hd
  rw [map_sub] at hb hd
  have h₁ : convexHull ℝ ({a, b, c} : Set ℝ²) ⊆ {x | f c ≤ f x} := by
    apply convexHull_min _ (convex_halfSpace_ge f.isLinear (f c))
    rintro x (rfl | rfl | rfl) <;> simp only [mem_ofPred_eq] <;> linarith
  have h₂ : convexHull ℝ ({a, d, c} : Set ℝ²) ⊆ {x | f x ≤ f c} := by
    apply convexHull_min _ (convex_halfSpace_le f.isLinear (f c))
    rintro x (rfl | rfl | rfl) <;> simp only [mem_ofPred_eq] <;> linarith
  let L := AffineSubspace.mk' c (LinearMap.ker f)
  have hL (x : ℝ²) : x ∈ L ↔ f x = f c := by
    rw [show L = AffineSubspace.mk' c (LinearMap.ker f) from rfl,
      AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]
  have hproper : L ≠ ⊤ := by
    intro h
    have he := (hL b).mp (by rw [h]; trivial)
    linarith
  exact measure_mono_null (fun x hx ↦ (hL x).mpr (le_antisymm (h₂ hx.2) (h₁ hx.1)))
    (volume.addHaar_affineSubspace L hproper)

private lemma trapezoid_of_shift {a y c : ℝ²} (hdist : dist a c = dist y c)
    (harea : orientedTriangleArea a y c = 1) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let b := y + t • (a - y)
    let d := c + t • (a - y)
    IsIsoscelesTrapezoid a b c d ∧ volume (convexHull ℝ ({a, b, c, d} : Set ℝ²)) = 1 := by
  intro b d
  have h₁ : orientedTriangleArea a b c = 1 - t := by
    simp [b, orientedTriangleArea_eq_det, Matrix.det_fin_three] at harea ⊢
    linear_combination (1 - t) * harea
  have h₂ : orientedTriangleArea b c d = t := by
    simp [b, d, orientedTriangleArea_eq_det, Matrix.det_fin_three] at harea ⊢
    linear_combination t * harea
  have h₃ : orientedTriangleArea a d c = -t := by
    simp [d, orientedTriangleArea_eq_det, Matrix.det_fin_three] at harea ⊢
    linear_combination -t * harea
  have h₄ : orientedTriangleArea d a b = 1 - t := by
    simp [d, b, orientedTriangleArea_eq_det, Matrix.det_fin_three] at harea ⊢
    linear_combination (1 - t) * harea
  have h₁' : 0 < orientedTriangleArea a b c := by linarith
  have h₃' : orientedTriangleArea a d c < 0 := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [isCcwConvexPolygon_four]
    refine ⟨sign_of_area_pos h₁', sign_of_area_pos (by linarith), sign_of_area_pos ?_,
      sign_of_area_pos (by linarith)⟩
    have hswap : orientedTriangleArea c d a = -orientedTriangleArea a d c := by
      simp [orientedTriangleArea_eq_det, Matrix.det_fin_three]
      ring
    linarith
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul]
    refine ⟨Units.mk0 ((t - 1) / t) (div_ne_zero (sub_ne_zero.mpr ht'.ne) ht.ne'), ?_⟩
    change ((t - 1) / t) • (d - c) = b - a
    dsimp [d, b]
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne']
    module
  · simpa only [b, d, dist_add_right] using hdist
  · have hp : AffineMap.lineMap d b t ∈ segment ℝ a c := by
      refine ⟨t, 1 - t, ht.le, by linarith, by ring, ?_⟩
      rw [AffineMap.lineMap_apply_module]
      dsimp [d, b]
      module
    have hm (u : ℝ²) : IsCompact (convexHull ℝ ({a, u, c} : Set ℝ²)) :=
      (by simp : Set.Finite ({a, u, c} : Set ℝ²)).isCompact_convexHull ℝ
    have hv := measure_union_add_inter (μ := volume) (convexHull ℝ ({a, b, c} : Set ℝ²))
      (hm d).isClosed.measurableSet
    rw [diagonal_null h₁' h₃', add_zero] at hv
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [split_at_crossing hp ⟨t, rfl⟩, hv, ENNReal.toReal_add (hm b).measure_lt_top.ne
      (hm d).measure_lt_top.ne, volume_triangle_eq_abs_oriented, volume_triangle_eq_abs_oriented,
      abs_of_pos h₁', abs_of_neg h₃']
    linarith

/--
Resolved true: Every formalized target is proved. Koizumi (arXiv:2501.01914, Proc. Amer. Math.
Soc.) proved that every measurable planar set of infinite measure contains the vertices of an
isosceles trapezoid, an isosceles triangle, and a right-angled triangle of area 1; Kovač and
Predojević (arXiv:2412.11725) proved the cyclic-quadrilateral case. Their negative answer for
convex polygons with congruent sides concerns a source variant that is not formalized here
(erdosproblems.com/353, checked 2026-10-22: proved (Lean)). This target holds: Koizumi
(arXiv:2501.01914): every measurable planar set of infinite measure contains the vertices of an
isosceles trapezoid of area 1. Source: Junnosuke Koizumi, Isosceles trapezoids of unit area with
vertices in sets of infinite planar measure, arXiv:2501.01914 (trapezoid, isosceles-triangle,
and right-triangle parts), Proc. Amer. Math. Soc. 153 (2025), 4753–4758,
https://arxiv.org/abs/2501.01914; Kovač–Predojević [KoPr24], Polygons of unit area with vertices
in sets of infinite planar measure, arXiv:2412.11725 (cyclic-quadrilateral positive and
congruent-sides negative parts), https://arxiv.org/abs/2412.11725. Moved from
`OpenConjectures/Geometry/ErdosProblem353`.
-/
public theorem conjecture_holds : conjecture := by
  intro A hA hvol
  obtain ⟨v, hv, hpos⟩ := many_translates hA hvol
  let w := twist unitAreaAngle v
  let E := {c : ℝ² | c ∈ A ∧ c + v ∈ A ∧ c + w ∈ A}
  have hm : MeasurableSet E := hA.inter ((hA.preimage (measurable_id.add measurable_const)).inter
    (hA.preimage (measurable_id.add measurable_const)))
  have hn := Measure.sub_mem_nhds_zero_of_addHaar_pos volume E hm hpos
  have htend : Filter.Tendsto (fun t : ℝ ↦ t • (v - w)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ ↦ t • (v - w)) := by fun_prop
    simpa only [zero_smul] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ t • (v - w) ∈ E - E := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), htend hn] with t ht he
    exact ⟨ht.1, ht.2, he⟩
  obtain ⟨t, ht, ht', htE⟩ := hsmall.exists
  obtain ⟨d, hd, c, hc, hdc⟩ := htE
  let a := c + v
  let y := c + w
  have hy : areaTwist c a = y := by simp only [areaTwist, a, y, w, add_sub_cancel_left]
  have he : t • (a - y) = d - c := by
    rw [show a - y = v - w by dsimp [a, y]; abel]
    exact hdc.symm
  refine ⟨a, hc.2.1, y + t • (a - y), ?_, c, hc.1, c + t • (a - y), ?_,
    trapezoid_of_shift ?_ ?_ ht ht'⟩
  · rw [he, show y + (d - c) = d + w by dsimp [y]; abel]
    exact hd.2.2
  · rw [he, add_sub_cancel]
    exact hd.1
  · rw [← hy, areaTwist_dist]
  · rw [← hy]
    exact areaTwist_oriented _ _ (by simpa only [a, add_sub_cancel_left] using hv)

end MathlibExt.Geometry.ErdosProblem353Wanted
