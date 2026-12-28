/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SphericalCap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.ContinuousMap.Weierstrass
import MathlibExt.Geometry.Spherical.AngleMetric

/-!
# Cap discrepancy of spherical Fekete points

Distance-product maximizers on the unit sphere have sublinear discrepancy uniformly over all
spherical caps. Averaging one-point replacements against surface measure bounds the logarithmic
energy. The power series for the logarithm then gives convergence of polynomial averages. Continuous
bounds for cap indicators and a finite cover of the height interval give uniform discrepancy.

T. F. Bloom, Erdős Problems, Problem #991, https://www.erdosproblems.com/991.
J. S. Brauchart, Optimal logarithmic energy points on the unit sphere,
Math. Comp. (2008), 1599–1613.


## Attribution
Source: T. F. Bloom, Erdős Problems, Problem #991, https://www.erdosproblems.com/991 (status
PROVED). UnsolvedMath record UM-30007113 (`EP-991`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Geometry.FeketePointsCapDiscrepancyErdosProblem991Wanted

open MathlibExt.Geometry.SphericalCapDiscrepancyErdosProblem988Wanted

/-- The product `∏ |w_i - w_j|` over ordered pairs of distinct points of `A`, the square of
`∏_{i<j} |w_i - w_j|` (so it has the same maximisers). -/
noncomputable def pairDistanceProduct (A : Finset UnitSphere) : ℝ :=
  ∏ p ∈ A.offDiag, dist p.1 p.2

/-- Erdős Problem 991: if `A ⊆ S²` with `|A| = n` maximises `∏_{i<j} |w_i - w_j|` among `n`-point
subsets of `S²`, then `max_C | |A ∩ C| - α_C n | = o(n)` over spherical caps `C` (`α_C` the
normalized area): for every `ε > 0` and all large `n`, every such maximiser has
`| |A ∩ C| - α_C n | ≤ ε n` for every cap `C` (`sphericalCap` and `normalizedArea` are those of
Problem 988). -/
def feketePointsCapDiscrepancySmall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset UnitSphere, A.card = n →
    (∀ B : Finset UnitSphere, B.card = n → pairDistanceProduct B ≤ pairDistanceProduct A) →
      ∀ v t, |(((A : Set UnitSphere) ∩ sphericalCap v t).ncard : ℝ) -
        normalizedArea (sphericalCap v t) * n| ≤ ε * n

open MeasureTheory Set Filter
open scoped BigOperators Pointwise Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "σ₀" => Measure.toSphere (volume : Measure E)

private noncomputable def σ : Measure UnitSphere := (σ₀ univ)⁻¹ • σ₀

private instance instSurfaceProbability : IsProbabilityMeasure σ where
  measure_univ := by
    rw [σ, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
    · exact fun h ↦ (Measure.toSphere_ne_zero volume) (Measure.measure_univ_eq_zero.mp h)
    · exact measure_ne_top _ _

private lemma surface_real (s : Set UnitSphere) : σ.real s = normalizedArea s := by
  rw [measureReal_def, normalizedArea, σ, smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

private lemma sphere_norm (x : UnitSphere) : ‖(x : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

private noncomputable def pole : UnitSphere :=
  ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩

private lemma sphere_preserving (U : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (LinearIsometryEquiv.toSphereIsometryEquiv U) σ σ := by
  have h : MeasurePreserving (LinearIsometryEquiv.toSphereIsometryEquiv U) σ₀ σ₀ := by
    let u := LinearIsometryEquiv.toSphereIsometryEquiv U
    have hu : MeasurableEmbedding u := u.toHomeomorph.measurableEmbedding
    refine ⟨hu.measurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hu.measurable hs, Measure.toSphere_apply' _ (hu.measurable hs),
      Measure.toSphere_apply' _ hs, ← U.measurePreserving.measure_preimage_emb
        U.toHomeomorph.measurableEmbedding (Ioo (0 : ℝ) 1 • Subtype.val '' s)]
    have hcone : Ioo (0 : ℝ) 1 • Subtype.val '' (u ⁻¹' s) =
        U ⁻¹' (Ioo (0 : ℝ) 1 • Subtype.val '' s) := by
      ext z
      change (∃ r ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Subtype.val '' (u ⁻¹' s), r • y = z) ↔
        ∃ r ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Subtype.val '' s, r • y = U z
      constructor
      · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨r, hr, U x, ⟨u x, hx, rfl⟩, (U.map_smul r x).symm⟩
      · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, hz⟩
        refine ⟨r, hr, U.symm x, ⟨u.symm x, ?_, rfl⟩, U.injective ?_⟩
        · simpa only [mem_preimage, IsometryEquiv.apply_symm_apply] using hx
        · simpa only [U.map_smul, U.apply_symm_apply] using hz
    rw [hcone]
  exact h.smul_measure _

private lemma exists_move_pole (v : UnitSphere) :
    ∃ U : E ≃ₗᵢ[ℝ] E, LinearIsometryEquiv.toSphereIsometryEquiv U v = pole := by
  refine ⟨(ℝ ∙ ((v : E) - pole))ᗮ.reflection, Subtype.ext ?_⟩
  exact Submodule.reflection_sub ((sphere_norm v).trans (sphere_norm pole).symm)

private noncomputable def height (v x : UnitSphere) : ℝ := inner ℝ (x : E) (v : E)

private lemma height_pole (x : UnitSphere) : height pole x = (x : E) 0 := by
  simp [height, pole, EuclideanSpace.inner_single_right]

private lemma height_map (U : E ≃ₗᵢ[ℝ] E) (v x : UnitSphere) :
    height (LinearIsometryEquiv.toSphereIsometryEquiv U v)
      (LinearIsometryEquiv.toSphereIsometryEquiv U x) = height v x :=
  U.inner_map_map x v

private lemma continuous_height (v : UnitSphere) : Continuous (height v) := by
  unfold height
  fun_prop

private lemma height_dist (v x : UnitSphere) : height v x = 1 - dist x v ^ 2 / 2 := by
  rw [height, real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sphere_norm, sphere_norm, Subtype.dist_eq, dist_eq_norm]
  ring

private lemma sphere_dist_le (x y : UnitSphere) : dist x y ≤ 2 := by
  have h := dist_triangle (x : E) 0 (y : E)
  rw [dist_zero_right, dist_zero_left, sphere_norm, sphere_norm] at h
  rw [Subtype.dist_eq]
  convert h using 1
  norm_num

private lemma height_mem (v x : UnitSphere) : height v x ∈ Icc (-1) 1 := by
  rw [height_dist]
  exact ⟨by nlinarith [sphere_dist_le x v, dist_nonneg (x := x) (y := v)],
    by linarith [sq_nonneg (dist x v)]⟩

private noncomputable def coordinateSplit (i : Fin 3) : E ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i)

private lemma coordinateSplit_preserving (i : Fin 3) :
    MeasurePreserving (coordinateSplit i) (volume : Measure E)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

private lemma ae_coordinate_ne_zero (i : Fin 3) :
    ∀ᵐ z ∂(volume : Measure E), z i ≠ 0 := by
  let e := coordinateSplit i
  have h : ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)),
      z.1 ≠ 0 := by
    have hm : MeasurableSet {z : ℝ × (Fin 2 → ℝ) | z.1 ≠ 0} :=
      (measurableSet_eq_fun (f := fun z : ℝ × (Fin 2 → ℝ) ↦ z.1)
        measurable_fst (measurable_const (a := (0 : ℝ)))).compl
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with a ha
    exact ae_of_all _ fun _ ↦ ha
  rw [← (coordinateSplit_preserving i).map_eq,
    e.measurableEmbedding.ae_map_iff] at h
  exact h

private lemma squared_latitude_null (t : ℝ) (ht : t ≠ 0) :
    (volume : Measure E) {z | (z 0) ^ 2 = t ^ 2 * ‖z‖ ^ 2} = 0 := by
  let e := coordinateSplit 1
  let P : ℝ × (Fin 2 → ℝ) → Prop :=
    fun y ↦ y.2 0 ^ 2 ≠ t ^ 2 * (y.2 0 ^ 2 + y.1 ^ 2 + y.2 1 ^ 2)
  have hp : MeasurableSet {y | P y} := by
    dsimp [P]
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  have h : ∀ᵐ y ∂(volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)), P y := by
    let sw : (Fin 2 → ℝ) × ℝ ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.prodComm
    rw [← Measure.prod_swap (μ := (volume : Measure (Fin 2 → ℝ)))]
    change ∀ᵐ y ∂Measure.map sw _, P y
    rw [sw.measurableEmbedding.ae_map_iff]
    refine (Measure.ae_prod_iff_ae_ae (p := fun y ↦ P (sw y)) (sw.measurable hp)).mpr ?_
    refine ae_of_all _ fun y ↦ ?_
    let d := Real.sqrt ((y 0) ^ 2 / t ^ 2 - (y 0) ^ 2 - (y 1) ^ 2)
    filter_upwards [(volume : Measure ℝ).ae_ne d,
      (volume : Measure ℝ).ae_ne (-d)] with a ha hb
    intro he
    change (y 0) ^ 2 = t ^ 2 * ((y 0) ^ 2 + a ^ 2 + (y 1) ^ 2) at he
    have ht' : t ^ 2 ≠ 0 := pow_ne_zero _ ht
    have hd : (y 0) ^ 2 / t ^ 2 - (y 0) ^ 2 - (y 1) ^ 2 = a ^ 2 := by
      field_simp
      linear_combination he
    have hsq : d ^ 2 = a ^ 2 := by
      dsimp [d]
      rw [hd, Real.sqrt_sq_eq_abs, sq_abs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hda | hda
    · exact ha hda.symm
    · exact hb (by linarith)
  rw [← (coordinateSplit_preserving 1).map_eq, e.measurableEmbedding.ae_map_iff] at h
  have h' : ∀ᵐ z ∂(volume : Measure E), (z 0) ^ 2 ≠ t ^ 2 * ‖z‖ ^ 2 := by
    filter_upwards [h] with z hz
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact hz
  simpa only [Filter.Eventually, mem_ae_iff, compl_ofPred, not_not] using h'

private lemma latitude_null_pole (t : ℝ) : σ {x | height pole x = t} = 0 := by
  rw [σ, smul_apply, Measure.toSphere_apply' _ (measurableSet_eq_fun
    (continuous_height pole).measurable measurable_const)]
  suffices (volume : Measure E)
      (Ioo (0 : ℝ) 1 • Subtype.val '' {x : UnitSphere | height pole x = t}) = 0 by
    rw [this, mul_zero, smul_zero]
  by_cases ht : t = 0
  · subst t
    refine measure_mono_null (t := {z : E | z 0 = 0}) ?_ ?_
    · rintro _ ⟨r, _, _, ⟨x, hx, rfl⟩, rfl⟩
      change height pole x = 0 at hx
      change r * (x : E) 0 = 0
      rw [← height_pole, hx, mul_zero]
    · simpa only [Filter.Eventually, mem_ae_iff, compl_ofPred, not_not] using
        ae_coordinate_ne_zero 0
  · refine measure_mono_null ?_ (squared_latitude_null t ht)
    rintro _ ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    change height pole x = t at hx
    change (r * (x : E) 0) ^ 2 = t ^ 2 * ‖r • (x : E)‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, sphere_norm, ← height_pole, hx]
    ring

private lemma latitude_null (v : UnitSphere) (t : ℝ) : σ {x | height v x = t} = 0 := by
  obtain ⟨U, hU⟩ := exists_move_pole v
  have hm := (sphere_preserving U).measure_preimage
    (s := {x | height pole x = t})
    (measurableSet_eq_fun (continuous_height pole).measurable measurable_const).nullMeasurableSet
  rw [← latitude_null_pole t, ← hm]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, ← hU, height_map]

private lemma ae_sphere_ne (v : UnitSphere) : ∀ᵐ x ∂σ, x ≠ v := by
  have hv : ∀ᵐ x ∂σ, height v x ≠ 1 := by
    simpa only [Filter.Eventually, mem_ae_iff, compl_ofPred, not_not] using latitude_null v 1
  filter_upwards [hv] with x hx
  rintro rfl
  exact hx (by simp [height_dist])

private noncomputable def cost (x y : UnitSphere) : ℝ :=
  -2 * Real.log (dist x y / 2)

private lemma cost_comm (x y : UnitSphere) : cost x y = cost y x := by
  simp only [cost, dist_comm]

private lemma cost_nonneg (x y : UnitSphere) : 0 ≤ cost x y := by
  have h := Real.log_nonpos (by positivity : 0 ≤ dist x y / 2) (by linarith [sphere_dist_le x y])
  dsimp [cost]
  linarith

private lemma integrable_coordinate_log (i : Fin 3) :
    IntegrableOn (fun z : E ↦ Real.log (z i / 2)) (Metric.ball 0 1) := by
  let e := coordinateSplit i
  let B := Metric.closedBall (0 : Fin 2 → ℝ) 1
  let I := Icc (-1 : ℝ) 1
  have hlog : IntegrableOn (fun a : ℝ ↦ Real.log (a / 2)) I := by
    have h := intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at h
    refine (h.sub (integrableOn_const (C := Real.log 2) (by simp))).congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)] with a ha
    exact (Real.log_div ha (by norm_num : (2 : ℝ) ≠ 0)).symm
  have hB : IsFiniteMeasure ((volume : Measure (Fin 2 → ℝ)).restrict B) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_closedBall_lt_top
  have H := hlog.comp_fst ((volume : Measure (Fin 2 → ℝ)).restrict B)
  rw [Measure.prod_restrict] at H
  have hp := (coordinateSplit_preserving i).restrict_preimage_emb e.measurableEmbedding (I ×ˢ B)
  have HH := (hp.integrable_comp_emb e.measurableEmbedding).mpr H
  refine IntegrableOn.mono_set HH fun z hz ↦ ?_
  change z i ∈ I ∧ (fun j : Fin 2 ↦ z (i.succAbove j)) ∈ B
  have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  constructor
  · exact abs_le.mp ((PiLp.norm_apply_le z i).trans hz'.le)
  · change (fun j : Fin 2 ↦ z (i.succAbove j)) ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    exact (PiLp.norm_apply_le z (i.succAbove j)).trans hz'.le

private lemma integrable_cost_pole : Integrable (fun x ↦ cost x pole) σ := by
  have h : Integrable (fun x ↦ cost x pole) σ₀ := by
    let R := Set.Iio (⟨1, one_pos⟩ : Set.Ioi (0 : ℝ))
    let ν := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
    let e := homeomorphUnitSphereProd E
    let V := (volume : Measure E).comap (Subtype.val : ({0}ᶜ : Set E) → E)
    let D : Set ({0}ᶜ : Set E) := e ⁻¹' (Set.univ ×ˢ R)
    have hpres := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)
    have hp := hpres.restrict_preimage_emb e.measurableEmbedding (Set.univ ×ˢ R)
    change MeasurePreserving e (V.restrict D) (((σ₀).prod ν).restrict (Set.univ ×ˢ R)) at hp
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hp
    apply Integrable.of_comp_fst (ν := ν.restrict R) _ _
    · apply (hp.integrable_comp_emb e.measurableEmbedding).mp
      have hD : D = Subtype.val ⁻¹' Metric.ball (0 : E) 1 := by
        ext z
        simp only [D, mem_preimage, mem_prod, mem_univ, true_and, R, mem_Iio,
          Metric.mem_ball, dist_zero_right]
        change (((homeomorphUnitSphereProd E) z).2 : ℝ) < 1 ↔ ‖(z : E)‖ < 1
        rw [homeomorphUnitSphereProd_apply_snd_coe]
      have hV : MeasurePreserving (Subtype.val : ({0}ᶜ : Set E) → E) V (volume : Measure E) :=
        ⟨measurable_subtype_coe, by
          dsimp only [V]
          rw [map_comap_subtype_coe (measurableSet_singleton _).compl,
            restrict_compl_singleton]⟩
      have hV' := hV.restrict_preimage
        (s := Metric.ball (0 : E) 1) Metric.isOpen_ball.measurableSet
      have hg := (hV'.integrable_comp_emb (MeasurableEmbedding.subtype_coe
        (measurableSet_singleton _).compl)).mpr ((integrable_coordinate_log 1).const_mul (-2))
      rw [← hD] at hg
      refine hg.mono' ?_ ?_
      · exact (Real.measurable_log.comp (measurable_dist.comp
          (e.continuous.fst.measurable.prodMk measurable_const) |>.div_const 2) |>.const_mul
          (-2)).aestronglyMeasurable
      · have hcoord : ∀ᵐ (z : ({0}ᶜ : Set E)) ∂V, (z : E) 1 ≠ 0 := by
          exact (ae_restrict_iff_subtype (μ := (volume : Measure E))
            (p := fun z : E ↦ z 1 ≠ 0) (measurableSet_singleton (0 : E)).compl).mp
            (ae_restrict_of_ae (ae_coordinate_ne_zero 1))
        filter_upwards [ae_restrict_mem (e.measurable (MeasurableSet.univ.prod measurableSet_Iio)),
          ae_restrict_of_ae hcoord] with z hz hcoord
        change z ∈ D at hz
        let x := (e z).1
        have hz_eq : ((e z).2 : ℝ) • (x : E) = (z : E) := by
          simpa only [x, e, homeomorphUnitSphereProd_symm_apply_coe] using
            congrArg Subtype.val (e.symm_apply_apply z)
        have hr : 0 < ((e z).2 : ℝ) := (e z).2.property
        have hr' : ((e z).2 : ℝ) ≤ 1 := hz.2.le
        have hb : |(z : E) 1| ≤ dist x pole := by
          have h₁ := PiLp.norm_apply_le ((x : E) - (pole : E)) (1 : Fin 3)
          have h₂ : ‖((x : E) - (pole : E)) 1‖ = |(x : E) 1| := by
            norm_num [pole, PiLp.sub_apply, PiLp.single_apply, Real.norm_eq_abs]
          rw [h₂, ← dist_eq_norm, ← Subtype.dist_eq] at h₁
          calc
            |(z : E) 1| = ((e z).2 : ℝ) * |(x : E) 1| := by
              rw [← hz_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
            _ ≤ dist x pole := (mul_le_of_le_one_left (abs_nonneg _) hr').trans h₁
        have hl := Real.log_le_log (div_pos (abs_pos.mpr hcoord) (by norm_num : (0 : ℝ) < 2))
          (div_le_div_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2))
        have ha : |(z : E) 1| / 2 = |(z : E) 1 / 2| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [ha, Real.log_abs] at hl
        change ‖cost x pole‖ ≤ -2 * Real.log ((z : E) 1 / 2)
        rw [Real.norm_eq_abs, abs_of_nonneg (cost_nonneg x pole), cost]
        linarith
    · intro he
      have hz : (ν.restrict R) univ = 0 := by simp [he]
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hz
      dsimp only [ν, R] at hz
      rw [Measure.volumeIoiPow_apply_Iio] at hz
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' hz
  exact h.smul_measure (ENNReal.inv_ne_top.mpr fun h ↦
    (Measure.toSphere_ne_zero volume) (Measure.measure_univ_eq_zero.mp h))

private lemma integrable_cost (v : UnitSphere) : Integrable (fun x ↦ cost x v) σ := by
  obtain ⟨U, hU⟩ := exists_move_pole v
  have h := (sphere_preserving U).integrable_comp_of_integrable integrable_cost_pole
  convert h using 1
  ext x
  rw [Function.comp_apply, ← hU, cost, cost,
    (LinearIsometryEquiv.toSphereIsometryEquiv U).dist_eq]

private noncomputable def meanCost : ℝ := ∫ x, cost x pole ∂σ

private lemma integral_radial (f : ℝ → ℝ) (v : UnitSphere) :
    (∫ x, f (dist x v) ∂σ) = ∫ x, f (dist x pole) ∂σ := by
  obtain ⟨U, hU⟩ := exists_move_pole v
  let u := LinearIsometryEquiv.toSphereIsometryEquiv U
  have h := (sphere_preserving U).integral_comp u.toHomeomorph.measurableEmbedding
    (fun x ↦ f (dist x pole))
  convert h using 2
  ext x
  rw [← hU]
  exact (congrArg f (u.dist_eq x v)).symm

private noncomputable def q (x v : UnitSphere) : ℝ := 1 - dist x v ^ 2 / 4

private lemma q_height (x v : UnitSphere) : q x v = (1 + height v x) / 2 := by
  rw [q, height_dist]
  ring

private lemma q_mem (x v : UnitSphere) : q x v ∈ Icc (0 : ℝ) 1 := by
  rw [q_height]
  have h := height_mem v x
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma continuous_q (v : UnitSphere) : Continuous (fun x ↦ q x v) := by
  unfold q
  fun_prop

private noncomputable def weight (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

private lemma weight_pos (k : ℕ) : 0 < weight k := by
  unfold weight
  positivity

private lemma cost_series {x v : UnitSphere} (h : x ≠ v) :
    HasSum (fun k : ℕ ↦ weight k * q x v ^ (k + 1)) (cost x v) := by
  have hd : 0 < dist x v := dist_pos.mpr h
  have hq : |q x v| < 1 := by
    rw [abs_of_nonneg (q_mem x v).1, q]
    nlinarith [sq_pos_of_pos hd]
  have he : 1 - q x v = (dist x v / 2) ^ 2 := by
    unfold q
    ring
  simpa [weight, div_eq_mul_inv, mul_comm, he, Real.log_pow, cost] using
    (Real.hasSum_pow_div_log_of_abs_lt_one hq)

private noncomputable def moment (k : ℕ) : ℝ := ∫ x, q x pole ^ k ∂σ

private lemma integral_q_pow (k : ℕ) (v : UnitSphere) :
    (∫ x, q x v ^ k ∂σ) = moment k :=
  integral_radial (fun d ↦ (1 - d ^ 2 / 4) ^ k) v

private lemma cost_partial_le {x v : UnitSphere} (h : x ≠ v) (N : ℕ) :
    (∑ k ∈ Finset.range N, weight k * q x v ^ (k + 1)) ≤ cost x v := by
  rw [← (cost_series h).tsum_eq]
  exact (cost_series h).summable.sum_le_tsum _ (fun k _ ↦
    mul_nonneg (weight_pos k).le (pow_nonneg (q_mem x v).1 _))

private lemma moment_series :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, weight k * moment (k + 1)) atTop (𝓝 meanCost) := by
  have hc := integrable_cost_pole
  have H := tendsto_integral_of_dominated_convergence (μ := σ)
    (fun x ↦ cost x pole)
    (F := fun N x ↦ ∑ k ∈ Finset.range N, weight k * q x pole ^ (k + 1))
    (fun N ↦ (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((continuous_q pole).pow _)).aestronglyMeasurable)
    hc
    (fun N ↦ (ae_sphere_ne pole).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact cost_partial_le hx N
      · exact Finset.sum_nonneg fun k _ ↦
          mul_nonneg (weight_pos _).le (pow_nonneg (q_mem x pole).1 _))
    ((ae_sphere_ne pole).mono fun x hx ↦ (cost_series hx).tendsto_sum_nat)
  unfold meanCost
  convert H using 1
  ext N
  rw [integral_finsetSum]
  · simp only [integral_const_mul, moment]
  · intro k _
    exact (continuous_const.mul ((continuous_q pole).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private def Maximizes (A : Finset UnitSphere) : Prop :=
  ∀ B : Finset UnitSphere, B.card = A.card → pairDistanceProduct B ≤ pairDistanceProduct A

private noncomputable def energy (A : Finset UnitSphere) : ℝ :=
  ∑ p ∈ A.offDiag, cost p.1 p.2

private lemma energy_eq (A : Finset UnitSphere) :
    energy A = 2 * ((A.offDiag.card : ℝ) * Real.log 2 - Real.log (pairDistanceProduct A)) := by
  rw [pairDistanceProduct, Real.log_prod (fun p hp ↦
    dist_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)]
  calc
    energy A = ∑ p ∈ A.offDiag, -2 * (Real.log (dist p.1 p.2) - Real.log 2) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [cost, Real.log_div (dist_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2) (by norm_num)]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring

private lemma energy_min {A B : Finset UnitSphere} (hA : Maximizes A) (hcard : B.card = A.card) :
    energy A ≤ energy B := by
  have hp (C : Finset UnitSphere) : 0 < pairDistanceProduct C :=
    Finset.prod_pos fun p hp ↦ dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
  have hlog := Real.log_le_log (hp B) (hA B hcard)
  rw [energy_eq, energy_eq]
  simp only [Finset.offDiag_card, hcard]
  linarith

open scoped Classical in
private lemma energy_insert {A : Finset UnitSphere} {x : UnitSphere} (hx : x ∉ A) :
    energy (insert x A) = energy A + 2 * ∑ y ∈ A, cost x y := by
  have h₁ : Disjoint A.offDiag ({x} ×ˢ A : Finset _) := by
    simp only [Finset.disjoint_left, Finset.mem_offDiag, Finset.mem_product, Finset.mem_singleton]
    grind
  have h₂ : Disjoint (A.offDiag ∪ ({x} ×ˢ A : Finset _)) (A ×ˢ {x}) := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_offDiag, Finset.mem_product,
      Finset.mem_singleton]
    grind
  rw [energy, Finset.offDiag_insert hx, Finset.sum_union h₂, Finset.sum_union h₁]
  simp only [Finset.sum_product, Finset.sum_singleton]
  simp_rw [cost_comm _ x, energy]
  ring

-- Compare each point with a one-point replacement averaged against surface measure.
open scoped Classical in
private lemma energy_le (A : Finset UnitSphere) (hA : Maximizes A) :
    energy A ≤ (A.offDiag.card : ℝ) * meanCost := by
  have hpoint (x : UnitSphere) (hx : x ∈ A) :
      (∑ y ∈ A.erase x, cost x y) ≤ ((A.erase x).card : ℝ) * meanCost := by
    let C := A.erase x
    have he : ∀ᵐ z ∂σ, z ∉ C := by
      have h : ∀ᵐ z ∂σ, ∀ y : C, z ≠ (y : UnitSphere) :=
        ae_all_iff.mpr fun y ↦ ae_sphere_ne y
      filter_upwards [h] with z hz hzC
      exact hz ⟨z, hzC⟩ rfl
    have hxC : x ∉ C := Finset.notMem_erase x A
    have hxA := Finset.insert_erase hx
    have hrep : ∀ᵐ z ∂σ, (∑ y ∈ C, cost x y) ≤ ∑ y ∈ C, cost z y := by
      filter_upwards [he] with z hz
      have hcard : (insert z C).card = A.card := by
        rw [← hxA, Finset.card_insert_of_notMem hz, Finset.card_insert_of_notMem hxC]
      have hh := energy_min hA hcard
      rw [← hxA, energy_insert hxC, energy_insert hz] at hh
      linarith
    have hi := integral_mono_ae (integrable_const (μ := σ) (∑ y ∈ C, cost x y))
      (integrable_finsetSum _ fun y _ ↦ integrable_cost y) hrep
    rw [integral_finsetSum _ (fun y _ ↦ integrable_cost y)] at hi
    have hm (y : UnitSphere) : (∫ z, cost z y ∂σ) = meanCost :=
      integral_radial (fun r ↦ -2 * Real.log (r / 2)) y
    simpa [hm, C, nsmul_eq_mul] using hi
  have hsum {g : UnitSphere → UnitSphere → ℝ} :
      (∑ p ∈ A.offDiag, g p.1 p.2) = ∑ x ∈ A, ∑ y ∈ A.erase x, g x y := by
    have h : A.offDiag = (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2) := by
      ext p
      simp [and_assoc]
    rw [h, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter, Finset.filter_ne]
  rw [energy, hsum]
  refine (Finset.sum_le_sum hpoint).trans_eq ?_
  rw [← Finset.sum_mul]
  congr 1
  have hc := hsum (g := fun _ _ ↦ 1)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hc.symm

private noncomputable def coordinate (x : UnitSphere) : Option (Fin 3) → ℝ
  | none => (Real.sqrt 2)⁻¹
  | some i => (x : E) i / Real.sqrt 2

private lemma coordinate_continuous (i : Option (Fin 3)) :
    Continuous (fun x ↦ coordinate x i) := by
  cases i <;> unfold coordinate <;> fun_prop

private lemma coordinate_kernel (x y : UnitSphere) :
    (∑ i, coordinate x i * coordinate y i) = q x y := by
  have hs₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Fintype.sum_option, q_height, height]
  simp only [coordinate, div_mul_div_comm, ← pow_two, hs₂, inv_pow]
  rw [← Finset.sum_div, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have h : (∑ i, (x : E) i * (y : E) i) = ∑ i, (y : E) i * (x : E) i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h]
  ring

-- Products of coordinates represent the powers of q as inner products.
private noncomputable def feature {k : ℕ} (i : Fin k → Option (Fin 3)) (x : UnitSphere) : ℝ :=
  ∏ j, coordinate x (i j)

private lemma continuous_feature {k : ℕ} (i : Fin k → Option (Fin 3)) :
    Continuous (feature i) :=
  continuous_finsetProd _ fun j _ ↦ coordinate_continuous (i j)

private lemma feature_kernel (k : ℕ) (x y : UnitSphere) :
    q x y ^ k = ∑ i : Fin k → Option (Fin 3), feature i x * feature i y := by
  rw [← coordinate_kernel]
  refine (Fintype.sum_pow _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact Finset.prod_mul_distrib

private noncomputable def average (A : Finset UnitSphere) (f : UnitSphere → ℝ) : ℝ :=
  (∑ x ∈ A, f x) / A.card

private noncomputable def gap (A : Finset UnitSphere) (k : ℕ) : ℝ :=
  ∑ i : Fin k → Option (Fin 3), (average A (feature i) - ∫ x, feature i x ∂σ) ^ 2

private lemma gap_nonneg (A : Finset UnitSphere) (k : ℕ) : 0 ≤ gap A k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma continuous_integrable {f : UnitSphere → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma average_mul (A : Finset UnitSphere) (f : UnitSphere → ℝ) (c : ℝ) :
    average A (fun x ↦ c * f x) = c * average A f := by
  rw [average, average, ← Finset.mul_sum, mul_div_assoc]

private lemma average_add (A : Finset UnitSphere) (f g : UnitSphere → ℝ) :
    average A (fun x ↦ f x + g x) = average A f + average A g := by
  simp [average, Finset.sum_add_distrib, add_div]

private lemma average_sum {ι : Type*} (s : Finset ι) (A : Finset UnitSphere)
    (f : ι → UnitSphere → ℝ) :
    average A (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, average A (f i) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

private lemma average_const {A : Finset UnitSphere} (hA : A.Nonempty) (c : ℝ) :
    average A (fun _ ↦ c) = c := by
  simp [average, Finset.sum_const, nsmul_eq_mul, (Nat.cast_ne_zero.mpr hA.card_ne_zero)]

private lemma gap_eq (A : Finset UnitSphere) (hA : A.Nonempty) (k : ℕ) :
    gap A k = average A (fun x ↦ average A (fun y ↦ q x y ^ k)) - moment k := by
  let μ (i : Fin k → Option (Fin 3)) := ∫ x, feature i x ∂σ
  let a (i : Fin k → Option (Fin 3)) := average A (feature i)
  have hsm (x : UnitSphere) : ∑ i, feature i x * μ i = moment k := by
    have hi := integral_q_pow k x
    simp_rw [feature_kernel, mul_comm _ (feature _ x)] at hi
    rw [integral_finsetSum _ (f := fun i y ↦ feature i x * feature i y) (fun i _ ↦
      continuous_integrable (continuous_const.mul (continuous_feature i)))] at hi
    simpa only [integral_const_mul, μ] using hi
  have hμ : (∑ i, μ i ^ 2) = moment k := by
    have hi := congrArg (fun f : UnitSphere → ℝ ↦ ∫ x, f x ∂σ) (funext hsm)
    rw [integral_finsetSum _ (f := fun i x ↦ feature i x * μ i) (fun i _ ↦
      continuous_integrable ((continuous_feature i).mul continuous_const))] at hi
    simpa [μ, integral_mul_const, pow_two] using hi
  have ha : (∑ i, a i * μ i) = moment k := by
    have hh := congrArg (average A) (funext hsm)
    rw [average_sum] at hh
    simp_rw [mul_comm (feature _ _) (μ _), average_mul, mul_comm (μ _) (average A _)] at hh
    simpa only [average_const hA, a] using hh
  have hsq : average A (fun x ↦ average A (fun y ↦ q x y ^ k)) = ∑ i, a i ^ 2 := by
    simp_rw [feature_kernel, average_sum, average_mul, mul_comm (feature _ _) (average A _),
      average_mul, ← pow_two, a]
  rw [hsq, gap]
  calc
    (∑ i, (a i - μ i) ^ 2) = (∑ i, a i ^ 2) - 2 * (∑ i, a i * μ i) + (∑ i, μ i ^ 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc,
        sub_sq]
    _ = _ := by rw [hμ, ha]; ring

private lemma meanCost_nonneg : 0 ≤ meanCost :=
  integral_nonneg fun _ ↦ cost_nonneg _ _

-- Each fixed truncation contributes a diagonal term proportional to the number of points.
open scoped Classical in
private lemma sum_weight_gap_le (A : Finset UnitSphere) (hA : A.Nonempty)
    (hmax : Maximizes A) (N : ℕ) :
    (∑ k ∈ Finset.range N, weight k * gap A (k + 1)) ≤
      meanCost - (∑ k ∈ Finset.range N, weight k * moment (k + 1)) +
        (∑ k ∈ Finset.range N, weight k) / A.card := by
  let n : ℝ := A.card
  have hn : 0 < n := Nat.cast_pos.mpr hA.card_pos
  have he := energy_le A hmax
  have hcard : (A.offDiag.card : ℝ) ≤ n ^ 2 := by
    rw [Finset.offDiag_card, pow_two]
    dsimp only [n]
    exact_mod_cast Nat.sub_le (A.card * A.card) A.card
  have hpair (k : ℕ) :
      n ^ 2 * (gap A k + moment k) =
        ∑ p ∈ A ×ˢ A, q p.1 p.2 ^ k := by
    rw [gap_eq A hA, sub_add_cancel, Finset.sum_product, average]
    simp_rw [average]
    rw [← Finset.sum_div]
    change n ^ 2 * (((∑ x ∈ A, ∑ y ∈ A, q x y ^ k) / n) / n) = _
    field_simp
  let truncated (x y : UnitSphere) := ∑ k ∈ Finset.range N, weight k * q x y ^ (k + 1)
  have hbulk : (∑ p ∈ A.offDiag, truncated p.1 p.2) ≤ n ^ 2 * meanCost :=
    (Finset.sum_le_sum fun p hp ↦ cost_partial_le (Finset.mem_offDiag.mp hp).2.2 N).trans
      (he.trans (mul_le_mul_of_nonneg_right hcard meanCost_nonneg))
  have hdiag : (∑ p ∈ A.diag, truncated p.1 p.2) = n * ∑ k ∈ Finset.range N, weight k := by
    calc
      _ = ∑ _p ∈ A.diag, ∑ k ∈ Finset.range N, weight k := by
        apply Finset.sum_congr rfl
        intro p hp
        have h := (Finset.mem_diag.mp hp).2
        simp [truncated, h, q]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.diag_card]
  have hmass :
      n ^ 2 * (∑ k ∈ Finset.range N, weight k * (gap A (k + 1) + moment (k + 1))) =
        ∑ p ∈ A ×ˢ A, truncated p.1 p.2 := by
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm (n ^ 2), hpair, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag A),
    hdiag] at hmass
  have hb := hmass.le.trans (add_le_add le_rfl hbulk)
  rw [mul_comm (n ^ 2) (∑ k ∈ Finset.range N, _)] at hb
  have hb' := (le_div_iff₀ (sq_pos_of_pos hn)).mpr hb
  have hr :
      (n * (∑ k ∈ Finset.range N, weight k) + n ^ 2 * meanCost) / n ^ 2 =
        meanCost + (∑ k ∈ Finset.range N, weight k) / n := by
    field_simp
    ring
  rw [hr] at hb'
  simp_rw [mul_add] at hb'
  rw [Finset.sum_add_distrib] at hb'
  change _ ≤ meanCost - _ + _ / n
  linarith

private lemma eventually_gap_small (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset UnitSphere, A.card = n → Maximizes A →
      A.Nonempty ∧ gap A (k + 1) ≤ δ := by
  let η := weight k * δ / 2
  have hη : 0 < η := by dsimp [η]; positivity [weight_pos k]
  have hlim := moment_series.eventually (lt_mem_nhds (sub_lt_self meanCost hη))
  obtain ⟨N, hN₁, hN₂⟩ := ((eventually_ge_atTop (k + 1)).and hlim).exists
  let c := ∑ j ∈ Finset.range N, weight j
  have hd := (tendsto_const_div_atTop_nhds_zero_nat c).eventually (gt_mem_nhds hη)
  filter_upwards [eventually_ge_atTop 1, hd] with n hn hn'
  intro A hcard hmax
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hA, (mul_le_mul_iff_right₀ (weight_pos k)).mp ?_⟩
  have hk : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hs := Finset.single_le_sum (f := fun j ↦ weight j * gap A (j + 1))
    (fun j _ ↦ mul_nonneg (weight_pos _).le (gap_nonneg _ _)) hk
  have hbound := sum_weight_gap_le A hA hmax N
  rw [hcard] at hbound
  exact hs.trans (hbound.trans (by dsimp [c] at hn'; dsimp [η] at *; linarith))

private lemma abs_coordinate_le_one (x : UnitSphere) (i : Option (Fin 3)) :
    |coordinate x i| ≤ 1 := by
  have hs : 1 ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2, sq_nonneg (Real.sqrt 2 - 1)]
  have hp : 0 < Real.sqrt 2 := by positivity
  cases i with
  | none =>
    rw [coordinate, abs_of_pos (inv_pos.mpr hp)]
    exact inv_le_one_of_one_le₀ hs
  | some i =>
    rw [coordinate, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact ((PiLp.norm_apply_le (x : E) i).trans_eq (sphere_norm x)).trans hs

private lemma abs_feature_le_one {k : ℕ} (i : Fin k → Option (Fin 3)) (x : UnitSphere) :
    |feature i x| ≤ 1 := by
  rw [feature, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ abs_coordinate_le_one x (i j))

private lemma average_q_difference (A : Finset UnitSphere) (k : ℕ) (v : UnitSphere) :
    average A (fun x ↦ q x v ^ k) - moment k =
      ∑ i : Fin k → Option (Fin 3),
        feature i v * (average A (feature i) - ∫ x, feature i x ∂σ) := by
  rw [← integral_q_pow k v]
  simp_rw [feature_kernel, mul_comm (feature _ _) (feature _ v), average_sum, average_mul]
  rw [integral_finsetSum _ (f := fun i x ↦ feature i v * feature i x) (fun i _ ↦
    continuous_integrable (continuous_const.mul (continuous_feature i)))]
  simp_rw [integral_const_mul, mul_sub, Finset.sum_sub_distrib]

private def Concentrates (f : ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ A : Finset UnitSphere, A.card = n → Maximizes A →
    ∀ v : UnitSphere, |average A (fun x ↦ f (q x v)) - ∫ x, f (q x v) ∂σ| ≤ δ

private lemma concentrates_pow (k : ℕ) : Concentrates (fun x ↦ x ^ k) := by
  intro δ hδ
  cases k with
  | zero =>
    filter_upwards [eventually_ge_atTop 1] with n hn A hcard _ v
    have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    simpa [average_const hA] using hδ.le
  | succ k =>
    let c := (Fintype.card (Fin (k + 1) → Option (Fin 3)) : ℝ)
    have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
    let η := δ / c
    have hη : 0 < η := div_pos hδ hc
    filter_upwards [eventually_gap_small k (sq_pos_of_pos hη)] with n hn A hcard hmax v
    have hg := (hn A hcard hmax).2
    rw [integral_q_pow, average_q_difference]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (k + 1) → Option (Fin 3), η := by
        apply Finset.sum_le_sum
        intro i hi
        let a := average A (feature i) - ∫ x, feature i x ∂σ
        have ha : a ^ 2 ≤ η ^ 2 :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg
            (average A (feature j) - ∫ x, feature j x ∂σ)) hi).trans hg
        have ha' : |a| ≤ η := by
          rw [← sq_abs a] at ha
          exact (sq_le_sq₀ (abs_nonneg _) hη.le).mp ha
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_feature_le_one i v) (abs_nonneg _)).trans
          (by simpa only [one_mul] using ha')
      _ = δ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        change c * (δ / c) = δ
        field_simp

private lemma concentrates_mul {f : ℝ → ℝ} (hf : Concentrates f) (c : ℝ) :
    Concentrates (fun x ↦ c * f x) := by
  intro δ hδ
  by_cases hc : c = 0
  · filter_upwards with n A _ _ v
    simpa [hc, average] using hδ.le
  · filter_upwards [hf (δ / |c|) (div_pos hδ (abs_pos.mpr hc))] with n hn A hcard hmax v
    simp_rw [average_mul, integral_const_mul, ← mul_sub, abs_mul]
    simpa only [mul_comm] using (le_div_iff₀ (abs_pos.mpr hc)).mp (hn A hcard hmax v)

private lemma concentrates_add {f g : ℝ → ℝ} (hf : Concentrates f) (hg : Concentrates g)
    (hfc : Continuous f) (hgc : Continuous g) : Concentrates (fun x ↦ f x + g x) := by
  intro δ hδ
  filter_upwards [hf (δ / 2) (by positivity), hg (δ / 2) (by positivity)]
    with n hn hm A hcard hmax v
  have hi : Integrable (fun x ↦ f (q x v)) σ := continuous_integrable (hfc.comp (continuous_q v))
  have hj : Integrable (fun x ↦ g (q x v)) σ := continuous_integrable (hgc.comp (continuous_q v))
  rw [average_add, integral_add hi hj, add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith [hn A hcard hmax v, hm A hcard hmax v])

private lemma concentrates_polynomial (p : Polynomial ℝ) : Concentrates p.eval := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simpa only [Polynomial.eval_add] using concentrates_add hp hr p.continuous r.continuous
  | monomial k c =>
    simpa only [Polynomial.eval_monomial] using concentrates_mul (concentrates_pow k) c

private lemma average_difference_le (A : Finset UnitSphere) (hA : A.Nonempty)
    {f g : UnitSphere → ℝ} {d : ℝ} (h : ∀ x, |f x - g x| ≤ d) :
    |average A f - average A g| ≤ d := by
  rw [average, average, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A.card),
    ← Finset.sum_sub_distrib, div_le_iff₀ (Nat.cast_pos.mpr hA.card_pos)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa [mul_comm d] using (Finset.sum_le_sum (s := A) (fun x _ ↦ h x)))

private lemma concentrates_continuous {f : ℝ → ℝ} (hf : Continuous f) : Concentrates f := by
  intro δ hδ
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (δ / 3) (by positivity)
  filter_upwards [eventually_ge_atTop 1, concentrates_polynomial p (δ / 3) (by positivity)]
    with n hn h A hcard hmax v
  let F := fun x ↦ f (q x v)
  let P := fun x ↦ p.eval (q x v)
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hb (x : UnitSphere) : |P x - F x| ≤ δ / 3 := (hp _ (q_mem x v)).le
  have h₁ := average_difference_le A hA hb
  have h₂ := h A hcard hmax v
  have h₃ : |(∫ x, P x ∂σ) - ∫ x, F x ∂σ| ≤ δ / 3 := by
    have hi : Integrable P σ := continuous_integrable (p.continuous.comp (continuous_q v))
    have hj : Integrable F σ := continuous_integrable (hf.comp (continuous_q v))
    rw [← integral_sub hi hj, ← Real.norm_eq_abs]
    have hx : ∀ᵐ x ∂σ, ‖P x - F x‖ ≤ δ / 3 := ae_of_all _ fun x ↦ by simpa using hb x
    simpa using norm_integral_le_of_norm_le_const hx
  rw [abs_le] at h₁ h₂ h₃ ⊢
  change -(δ) ≤ average A F - (∫ x, F x ∂σ) ∧ _
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

private noncomputable def ramp (t d r : ℝ) : ℝ := max 0 (min 1 ((r - t) / d))

private lemma continuous_ramp (t d : ℝ) : Continuous (ramp t d) := by
  unfold ramp
  fun_prop

private lemma ramp_nonneg (t d r : ℝ) : 0 ≤ ramp t d r := le_max_left _ _

private lemma ramp_le_one (t d r : ℝ) : ramp t d r ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma ramp_zero {t d r : ℝ} (hd : 0 < d) (hr : r ≤ t) : ramp t d r = 0 := by
  unfold ramp
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hd.le))

private lemma ramp_one {t d r : ℝ} (hd : 0 < d) (hr : t + d ≤ r) : ramp t d r = 1 := by
  have h : 1 ≤ (r - t) / d := (le_div_iff₀ hd).mpr (by linarith)
  simp only [ramp, min_eq_left h, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]

private lemma ae_q_ne (t : ℝ) : ∀ᵐ x ∂σ, q x pole ≠ t := by
  have h : ∀ᵐ x ∂σ, height pole x ≠ 2 * t - 1 := by
    simpa only [Filter.Eventually, mem_ae_iff, compl_ofPred, not_not] using
      latitude_null pole (2 * t - 1)
  filter_upwards [h] with x hx he
  rw [q_height] at he
  exact hx (by linarith)

private lemma exists_ramp_gap (t δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ (∫ x, ramp (t - 2 * d) d (q x pole) ∂σ) -
      (∫ x, ramp (t + d) d (q x pole) ∂σ) < δ := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  let F (n : ℕ) (x : UnitSphere) : ℝ :=
    ramp (t - 2 * d n) (d n) (q x pole) - ramp (t + d n) (d n) (q x pole)
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    simpa only [Function.comp_def, Nat.cast_succ] using h.comp (tendsto_add_atTop_nat 1)
  have hF (n : ℕ) : Continuous (F n) :=
    ((continuous_ramp _ _).comp (continuous_q _)).sub
      ((continuous_ramp _ _).comp (continuous_q _))
  have ht : Tendsto (fun n ↦ ∫ x, F n x ∂σ) atTop (𝓝 0) := by
    simpa only [integral_zero] using (tendsto_integral_of_dominated_convergence
      (f := fun _ ↦ 0) (fun _ ↦ 1) (fun n ↦ (hF n).aestronglyMeasurable)
      (integrable_const (μ := σ) 1)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        dsimp [F]
        constructor <;> linarith [ramp_nonneg (t - 2 * d n) (d n) (q x pole),
          ramp_le_one (t - 2 * d n) (d n) (q x pole),
          ramp_nonneg (t + d n) (d n) (q x pole), ramp_le_one (t + d n) (d n) (q x pole)])
      ((ae_q_ne t).mono fun x hx ↦ by
        apply tendsto_const_nhds.congr'
        rcases lt_or_gt_of_ne hx with h | h
        · filter_upwards [hd.eventually (gt_mem_nhds (show 0 < (t - q x pole) / 2 by linarith))]
            with n hn
          dsimp [F]
          rw [ramp_zero (hpos n) (by linarith),
            ramp_zero (hpos n) (by linarith [hpos n]), sub_zero]
        · filter_upwards [hd.eventually (gt_mem_nhds (show 0 < (q x pole - t) / 2 by linarith))]
            with n hn
          dsimp [F]
          rw [ramp_one (hpos n) (by linarith [hpos n]), ramp_one (hpos n) (by linarith), sub_self]))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨d n, hpos n, ?_⟩
  have hu : Integrable (fun x ↦ ramp (t - 2 * d n) (d n) (q x pole)) σ :=
    continuous_integrable ((continuous_ramp _ _).comp (continuous_q _))
  have hl : Integrable (fun x ↦ ramp (t + d n) (d n) (q x pole)) σ :=
    continuous_integrable ((continuous_ramp _ _).comp (continuous_q _))
  rwa [← integral_sub hu hl]

private lemma q_integral_invariant (f : ℝ → ℝ) (v : UnitSphere) :
    (∫ x, f (q x v) ∂σ) = ∫ x, f (q x pole) ∂σ :=
  integral_radial (fun d ↦ f (1 - d ^ 2 / 4)) v

private lemma average_mono (A : Finset UnitSphere) {f g : UnitSphere → ℝ}
    (h : ∀ x, f x ≤ g x) : average A f ≤ average A g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ h x) (Nat.cast_nonneg _)

private noncomputable def capIndicator (v : UnitSphere) (u : ℝ) : UnitSphere → ℝ :=
  ({y | u ≤ q y v} : Set UnitSphere).indicator (fun _ ↦ 1)

private lemma measurable_qCap (v : UnitSphere) (u : ℝ) :
    MeasurableSet {x | u ≤ q x v} :=
  isClosed_le continuous_const (continuous_q v) |>.measurableSet

private lemma integrable_capIndicator (v : UnitSphere) (u : ℝ) :
    Integrable (capIndicator v u) σ :=
  (integrable_const 1).indicator (measurable_qCap v u)

private lemma ramp_sandwich (v : UnitSphere) {u t d : ℝ} (hd : 0 < d)
    (hu : u ∈ Ioo (t - d) (t + d)) (x : UnitSphere) :
    ramp (t + d) d (q x v) ≤ capIndicator v u x ∧
      capIndicator v u x ≤ ramp (t - 2 * d) d (q x v) := by
  by_cases hx : u ≤ q x v
  · have h : x ∈ {y | u ≤ q y v} := hx
    simp only [capIndicator, indicator_of_mem h, ramp_one hd (by linarith [hu.1] :
      t - 2 * d + d ≤ q x v), le_refl, and_true]
    exact ramp_le_one _ _ _
  · have h : x ∉ {y | u ≤ q y v} := hx
    simp only [capIndicator, indicator_of_notMem h, ramp_zero hd (by
      linarith [hu.2, lt_of_not_ge hx] : q x v ≤ t + d), le_refl, true_and]
    exact ramp_nonneg _ _ _

open scoped Classical in
private lemma eventually_cap_average (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset UnitSphere, A.card = n → Maximizes A →
      A.Nonempty ∧ ∀ v u, |average A (capIndicator v u) - ∫ x, capIndicator v u x ∂σ| ≤ ε := by
  let T := Icc (0 : ℝ) 1
  choose d hd hg using fun t : T ↦ exists_ramp_gap t (ε / 2) (by positivity)
  let U (t : T) := Ioo ((t : ℝ) - d t) ((t : ℝ) + d t)
  have hcover : T ⊆ ⋃ t, U t := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, ⟨by linarith [hd ⟨t, ht⟩], by linarith [hd ⟨t, ht⟩]⟩⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ ↦ isOpen_Ioo) hcover
  have he : ∀ᶠ n : ℕ in atTop, ∀ t ∈ s,
      ∀ A : Finset UnitSphere, A.card = n → Maximizes A → ∀ v : UnitSphere,
        |average A (fun x ↦ ramp (t + d t) (d t) (q x v)) -
          ∫ x, ramp (t + d t) (d t) (q x v) ∂σ| ≤ ε / 2 ∧
        |average A (fun x ↦ ramp (t - 2 * d t) (d t) (q x v)) -
          ∫ x, ramp (t - 2 * d t) (d t) (q x v) ∂σ| ≤ ε / 2 := by
    apply (s.eventually_all).mpr
    intro t _
    filter_upwards [concentrates_continuous (continuous_ramp (t + d t) (d t)) (ε / 2)
      (by positivity), concentrates_continuous (continuous_ramp (t - 2 * d t) (d t)) (ε / 2)
      (by positivity)] with n hl hu A hcard hmax v
    exact ⟨hl A hcard hmax v, hu A hcard hmax v⟩
  filter_upwards [he, eventually_ge_atTop 1] with n hn hn' A hcard hmax
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hA, fun v u ↦ ?_⟩
  rcases le_or_gt u 0 with hu | hu
  · have h : capIndicator v u = fun _ ↦ 1 := by
      ext x
      exact indicator_of_mem (hu.trans (q_mem x v).1) _
    simpa [h, average_const hA] using hε.le
  rcases le_or_gt u 1 with hu' | hu'
  · obtain ⟨t, hts, ht⟩ := mem_iUnion₂.mp (hs ⟨hu.le, hu'⟩)
    have h := hn t hts A hcard hmax v
    have hgap := hg t
    rw [← q_integral_invariant (ramp (t - 2 * d t) (d t)) v,
      ← q_integral_invariant (ramp (t + d t) (d t)) v] at hgap
    have hi := integrable_capIndicator v u
    have hl : Integrable (fun x ↦ ramp (t + d t) (d t) (q x v)) σ :=
      continuous_integrable ((continuous_ramp _ _).comp (continuous_q v))
    have hu : Integrable (fun x ↦ ramp (t - 2 * d t) (d t) (q x v)) σ :=
      continuous_integrable ((continuous_ramp _ _).comp (continuous_q v))
    have H := ramp_sandwich v (hd t) ht
    have ha₁ := average_mono A fun x ↦ (H x).1
    have ha₂ := average_mono A fun x ↦ (H x).2
    have hi₁ := integral_mono hl hi fun x ↦ (H x).1
    have hi₂ := integral_mono hi hu fun x ↦ (H x).2
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h.1).1, (abs_le.mp h.2).2]
  · have h : capIndicator v u = fun _ ↦ 0 := by
      ext x
      exact indicator_of_notMem (not_le.mpr ((q_mem x v).2.trans_lt hu')) _
    simpa [h, average_const hA] using hε.le

private lemma cap_level_eq (v : UnitSphere) (t : ℝ) :
    {x | (1 + t) / 2 ≤ q x v} = sphericalCap v t := by
  ext x
  simp only [mem_ofPred_eq, q_height, sphericalCap]
  change (1 + t) / 2 ≤ (1 + height v x) / 2 ↔ t ≤ height v x
  constructor <;> intro hx <;> linarith

open scoped Classical in
private lemma cap_average_eq (A : Finset UnitSphere) (v : UnitSphere) (t : ℝ) :
    average A (capIndicator v ((1 + t) / 2)) =
      (((A : Set UnitSphere) ∩ sphericalCap v t).ncard : ℝ) / A.card := by
  have hc : (↑(A.filter fun x ↦ x ∈ sphericalCap v t) : Set UnitSphere) =
      (A : Set UnitSphere) ∩ sphericalCap v t := by ext; simp
  rw [average, capIndicator, cap_level_eq, ← hc, Set.ncard_coe_finset]
  congr 1
  calc
    _ = ∑ _x ∈ A.filter (fun x ↦ x ∈ sphericalCap v t), (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      rw [Set.indicator_apply]
    _ = _ := by simp

private lemma cap_integral_eq (v : UnitSphere) (t : ℝ) :
    (∫ x, capIndicator v ((1 + t) / 2) x ∂σ) = normalizedArea (sphericalCap v t) := by
  change (∫ x, ({y | (1 + t) / 2 ≤ q y v} : Set UnitSphere).indicator
    (1 : UnitSphere → ℝ) x ∂σ) = _
  rw [integral_indicator_one (measurable_qCap v _), cap_level_eq, surface_real]

/--
Resolved true: Brauchart proved that the spherical cap discrepancy of `n` points maximising `∏_{i<j}
|w_i - w_j|` (optimal logarithmic energy points) is `≪ n^{3/4} = o(n)`, improved to `≪ n^{2/3}` by
Marzo and Mas; erdosproblems.com/991 lists the problem as proved. Source: T. F. Bloom, Erdős
Problems, Problem #991, https://www.erdosproblems.com/991 (status PROVED); resolution: J. S.
Brauchart, Optimal logarithmic energy points on the unit sphere, Math. Comp. (2008), 1599-1613,
erdosproblems.com/991: Brauchart proves that the cap discrepancy of such maximisers is ≪ n^{3/4}
(the qualitative o(n) follows from classical potential theory); Marzo and Mas give ≪ n^{2/3},
https://www.erdosproblems.com/991.
-/
public theorem feketePointsCapDiscrepancySmall_holds : feketePointsCapDiscrepancySmall
 := by
  intro ε hε
  filter_upwards [eventually_cap_average ε hε] with n hn A hcard hmax v t
  have h := hn A hcard (fun B hB ↦ hmax B (hB.trans hcard))
  have hp := h.2 v ((1 + t) / 2)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (hcard ▸ h.1.card_pos)
  rw [cap_average_eq, cap_integral_eq, hcard, div_sub' hn'.ne', abs_div, abs_of_pos hn',
    div_le_iff₀ hn'] at hp
  simpa only [mul_comm (n : ℝ)] using hp

end MathlibExt.Geometry.FeketePointsCapDiscrepancyErdosProblem991Wanted
