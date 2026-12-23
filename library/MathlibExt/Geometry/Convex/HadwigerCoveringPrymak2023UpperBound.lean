/-
The material in the Hadwiger3D namespace is adapted from the ancillary Lean files of
Dror Aiger, Sariel Har-Peled and Goran Žužić, Hadwiger's Covering Conjecture in Three
Dimensions, arXiv:2611.32334v3, https://arxiv.org/abs/2611.32334v3 (Appendix A).
The source lists no separate Copyright holder. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). The files have been combined, edited
and ported to the current Lean version. Source files in hadwiger_3d_lean.tar.gz are
  Solution/Background/SphericalBasic.lean
  Solution/Background/SphericalCoords.lean
  Solution/Background/SphericalApplications.lean
  Solution/Background/Sym3.lean
  Solution/Background/ELR/ConvexHelpers.lean
  Solution/Background/ELR/MeasureZero.lean
  Solution/Background/ELR/SliceProfile.lean
  Solution/Background/ELR/Slice.lean
  Solution/Background/ELR/SegmentFree.lean
  Solution/Section2_Prelims.lean
  Solution/AppendixA1_IlluminationEquiv.lean
  Solution/Section3_1_CurveCovering.lean
  Solution/Section3_2_ShadowBoundary.lean
  Solution/AppendixA2_John.lean
  Solution/AppendixA3_MeanWidth.lean
  Solution/Section3_3_JohnMeanWidth.lean
  Solution/Background/SphericalDihedral.lean
  Solution/Background/SphericalGreatCircle.lean
  Solution/Background/Polytope/Approx.lean
  Solution/Background/Polytope/Combinatorics.lean
  Solution/Background/Polytope/GoodDirs.lean
  Solution/Background/Polytope/Planar2D.lean
  Solution/Background/Polytope/ShadowCurve.lean
  Solution/Background/Polytope/Cauchy2D.lean
  Solution/Section3_4_PolyhedralCrofton.lean
  Solution/Section3_5_MainProof.lean
-/

/-
Original additions, port, and wrapper: Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.IlluminationFiniteMinimum
public import MathlibExt.Geometry.Convex.IlluminationInteriorCovering
public import MathlibExt.Geometry.Convex.IlluminationInteriorEquivalence
public import MathlibExt.Geometry.Convex.IlluminationUniformInteriorCovering
public import MathlibExt.Geometry.Convex.UniformSymmetricExternalIllumination
public import MathlibExt.Geometry.Convex.IlluminationHomothetEquivalence
public import MathlibExt.Geometry.Convex.CoveringHomothetInteriorEquivalence
import MathlibExt.Analysis.Convex.Straszewicz
import Mathlib

/-!
# Fourteen interior translates in dimension three

`ConvexCovering.prymak2023UpperBound` gives a cover of every three-dimensional convex body
by fourteen translates of its interior. We first prove the eight-homothet bound of Aiger,
Har-Peled and Žužić (arXiv:2611.32334v3, Theorem 1.1). For a body that is not an affine cube,
two opposite directions illuminate the points off a shadow boundary and six directions
illuminate its six short arcs. We repeat six of the eight homothets and convert the resulting
cover to interior translates via directional illumination.
-/

/- Background · SphericalBasic -/
section

open Set Metric MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D

noncomputable section

abbrev R3 := EuclideanSpace ℝ (Fin 3)

abbrev unitBall : Set R3 := Metric.closedBall (0 : R3) 1

abbrev S2 := Metric.sphere (0 : R3) 1

def stdBasisVec (i : Fin 3) : R3 :=
  EuclideanSpace.single i (1 : ℝ)

lemma norm_stdBasisVec (i : Fin 3) : ‖stdBasisVec i‖ = 1 := by
  simp [stdBasisVec]

lemma inner_stdBasisVec (i : Fin 3) (x : R3) : inner ℝ (stdBasisVec i) x = x i := by
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

lemma inner_stdBasisVec_right (x : R3) (i : Fin 3) : inner ℝ x (stdBasisVec i) = x i := by
  simp [stdBasisVec, EuclideanSpace.inner_single_right]

lemma orthonormal_stdBasisVec : Orthonormal ℝ stdBasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

abbrev Perp (ξ : R3) : Submodule ℝ R3 :=
  (Submodule.span ℝ ({ξ} : Set R3))ᗮ

lemma mem_perp_iff (ξ z : R3) : z ∈ Perp ξ ↔ inner ℝ z ξ = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]

noncomputable def piW (ξ : R3) : R3 →L[ℝ] Perp ξ :=
  (Perp ξ).orthogonalProjectionOnto

theorem piW_coe_eq_sub_inner {ξ : R3} (hξ : ‖ξ‖ = 1) (x : R3) :
    (piW ξ x : R3) = x - inner ℝ x ξ • ξ := by
  let v : R3 := x - inner ℝ x ξ • ξ
  have hv_mem : v ∈ Perp ξ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [v, inner_sub_left, inner_smul_left, hξ]
  have hx_decomp : x - v ∈ (Perp ξ)ᗮ := by
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]
    exact ⟨inner ℝ x ξ, by simp [v]⟩
  have huniq : piW ξ x = ⟨v, hv_mem⟩ := by
    have h1 : piW ξ v = ⟨v, hv_mem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv_mem⟩
    have h2 : piW ξ (x - v) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx_decomp
    have h3 : piW ξ x - piW ξ v = 0 := by rw [← map_sub, h2]
    exact (sub_eq_zero.mp h3).trans h1
  exact congrArg Subtype.val huniq

def IsOrthonormalPair {ξ : R3} (e1 e2 : Perp ξ) : Prop :=
  ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ inner ℝ e1 e2 = 0

noncomputable def uVec {ξ : R3} (e1 e2 : Perp ξ) (θ : ℝ) : Perp ξ :=
  Real.cos θ • e1 + Real.sin θ • e2

noncomputable def σSphere : Measure S2 :=
  ((volume : Measure R3).toSphere Set.univ)⁻¹ • (volume : Measure R3).toSphere

instance instIsProbabilityMeasure_σSphere : IsProbabilityMeasure σSphere := by
  refine ⟨?_⟩
  unfold σSphere
  rw [smul_apply, smul_eq_mul]
  have hne0 : (volume : Measure R3).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    rw [hfin]
    have hball : (volume : Measure R3) (Metric.ball (0 : R3) 1) ≠ 0 :=
      isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one)
    exact mul_ne_zero (by norm_num) hball
  have hneTop : (volume : Measure R3).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  exact ENNReal.inv_mul_cancel hne0 hneTop

instance instIsOpenPosMeasure_σSphere : σSphere.IsOpenPosMeasure := by
  unfold σSphere
  have hne0 : ((volume : Measure R3).toSphere Set.univ)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  exact {
    open_pos := fun U hUo hUne => by
      rw [smul_apply, smul_eq_mul]
      exact mul_ne_zero hne0 (Measure.IsOpenPosMeasure.open_pos U hUo hUne)
  }

def sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 → S2 :=
  fun u => ⟨Q u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩

@[simp]
lemma sphereMap_coe (Q : R3 ≃ₗᵢ[ℝ] R3) (u : S2) : (sphereMap Q u : R3) = Q u.1 := rfl

lemma continuous_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : Continuous (sphereMap Q) :=
  Continuous.subtype_mk (Q.continuous.comp continuous_subtype_val) _

def sphereHomeomorph (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ₜ S2 where
  toFun := sphereMap Q
  invFun := sphereMap Q.symm
  left_inv u := Subtype.ext (Q.symm_apply_apply u.1)
  right_inv u := Subtype.ext (Q.apply_symm_apply u.1)
  continuous_toFun := continuous_sphereMap Q
  continuous_invFun := continuous_sphereMap Q.symm

def sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ᵐ S2 :=
  (sphereHomeomorph Q).toMeasurableEquiv

@[simp]
lemma coe_sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) :
    ⇑(sphereMeasurableEquiv Q) = sphereMap Q := rfl

lemma toSphere_univ_R3 :
    (volume : Measure R3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

theorem σSphere_eq_div_four_pi :
    σSphere = (ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure R3).toSphere := by
  rw [σSphere, toSphere_univ_R3]

lemma toSphere_preimage_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) {s : Set S2} (hs : MeasurableSet s) :
    (volume : Measure R3).toSphere (sphereMap Q ⁻¹' s) = (volume : Measure R3).toSphere s := by
  have hs' : MeasurableSet (sphereMap Q ⁻¹' s) := (continuous_sphereMap Q).measurable hs
  rw [Measure.toSphere_apply' _ hs', Measure.toSphere_apply' _ hs]
  congr 1
  have hpre :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' (sphereMap Q ⁻¹' s)) =
        Q ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, (sphereMap Q u).1, ⟨sphereMap Q u, hu, rfl⟩, ?_⟩
      simp [sphereMap, map_smul]
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hEq⟩
      refine ⟨r, hr, (sphereMap Q.symm v).1, ⟨sphereMap Q.symm v, ?_, rfl⟩, ?_⟩
      · simpa [sphereMap] using hv
      · apply Q.injective
        simpa [sphereMap, map_smul] using hEq
  rw [hpre]
  exact Q.measurePreserving.measure_preimage_emb Q.toMeasurableEquiv.measurableEmbedding _

theorem sphereMap_measurePreserving (Q : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving (sphereMap Q) σSphere σSphere := by
  refine ⟨(continuous_sphereMap Q).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_sphereMap Q).measurable hs]
  simp only [σSphere, smul_apply, smul_eq_mul]
  rw [toSphere_preimage_sphereMap Q hs]

theorem σSphere_preimage_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (A : Set S2) :
    σSphere (sphereMap Q ⁻¹' A) = σSphere A :=
  (sphereMap_measurePreserving Q).measure_preimage_emb
    (sphereMeasurableEquiv Q).measurableEmbedding A

theorem integral_comp_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (g : S2 → ℝ) :
    ∫ u : S2, g (sphereMap Q u) ∂σSphere = ∫ u : S2, g u ∂σSphere :=
  (sphereMap_measurePreserving Q).integral_comp
    (sphereMeasurableEquiv Q).measurableEmbedding g

theorem lintegral_comp_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (g : S2 → ℝ≥0∞) :
    ∫⁻ u : S2, g (sphereMap Q u) ∂σSphere = ∫⁻ u : S2, g u ∂σSphere :=
  (sphereMap_measurePreserving Q).lintegral_comp_emb
    (sphereMeasurableEquiv Q).measurableEmbedding g

theorem σSphere_greatCircle_eq_zero {n : R3} (hn : n ≠ 0) :
    σSphere {u : S2 | inner ℝ n u.1 = 0} = 0 := by
  unfold σSphere
  rw [smul_apply, smul_eq_mul]
  suffices h0 : (volume : Measure R3).toSphere {u : S2 | inner ℝ n u.1 = 0} = 0 by
    simp [h0]
  have hmeas : MeasurableSet {u : S2 | inner ℝ n u.1 = 0} :=
    isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const |>.measurableSet
  rw [Measure.toSphere_apply' _ hmeas]
  have hsub :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' {u : S2 | inner ℝ n u.1 = 0}) ⊆
        (Perp n : Set R3) := by
    rintro x ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_smul_right, hu, mul_zero]
  have hneTop : Perp n ≠ ⊤ := by
    intro htop
    have hmem : n ∈ Perp n := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
    exact hn (inner_self_eq_zero.mp hmem)
  have hvol0 : (volume : Measure R3) (Perp n : Set R3) = 0 :=
    Measure.addHaar_submodule volume (Perp n) hneTop
  rw [measure_mono_null hsub hvol0, mul_zero]

def linearIsometryEquivOfOrthonormal {f : Fin 3 → R3} (hf : Orthonormal ℝ f) :
    R3 ≃ₗᵢ[ℝ] R3 :=
  let b : OrthonormalBasis (Fin 3) ℝ R3 :=
    (basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
      (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hf)
  b.repr.symm

lemma linearIsometryEquivOfOrthonormal_apply {f : Fin 3 → R3} (hf : Orthonormal ℝ f) (i : Fin 3) :
    linearIsometryEquivOfOrthonormal hf (stdBasisVec i) = f i := by
  unfold linearIsometryEquivOfOrthonormal stdBasisVec
  dsimp only
  set b : OrthonormalBasis (Fin 3) ℝ R3 :=
    (basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
      (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hf)
  have hbi : b i = f i := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [← hbi]
  apply b.repr.injective
  rw [b.repr.apply_symm_apply]
  ext j
  simp

lemma exists_orthonormalPair_in_perp {w : R3} (hw : ‖w‖ = 1) :
    ∃ e1 e2 : Perp w, IsOrthonormalPair e1 e2 := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    norm_num at hw
  have hdim : Module.finrank ℝ (Perp w) = 2 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set R3)) +
        Module.finrank ℝ (Perp w) = Module.finrank ℝ R3 :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w} : Set R3))
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set R3)) = 1 :=
      finrank_span_singleton hw0
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  let b : OrthonormalBasis (Fin 2) ℝ (Perp w) :=
    (stdOrthonormalBasis ℝ (Perp w)).reindex (finCongr hdim)
  refine ⟨b 0, b 1, ?_, ?_, ?_⟩
  · exact b.orthonormal.1 0
  · exact b.orthonormal.1 1
  · exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

lemma orthonormal_triple_of_perp {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    Orthonormal ℝ ![e1.1, e2.1, w] := by
  rcases h with ⟨h1, h2, h12⟩
  have h1w : inner ℝ e1.1 w = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp e1.2
  have h2w : inner ℝ e2.1 w = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp e2.2
  have hw1 : inner ℝ w e1.1 = 0 := by rw [real_inner_comm, h1w]
  have hw2 : inner ℝ w e2.1 = 0 := by rw [real_inner_comm, h2w]
  have h12' : inner ℝ e1.1 e2.1 = 0 := h12
  have h21' : inner ℝ e2.1 e1.1 = 0 := by rw [real_inner_comm, h12']
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using hw
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

def linearIsometryEquivOfPerpPair {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) : R3 ≃ₗᵢ[ℝ] R3 :=
  linearIsometryEquivOfOrthonormal (orthonormal_triple_of_perp hw h)

lemma linearIsometryEquivOfPerpPair_e0 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 0) = e1.1 := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 0

lemma linearIsometryEquivOfPerpPair_e1 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 1) = e2.1 := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 1

lemma linearIsometryEquivOfPerpPair_e2 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 2) = w := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 2

lemma exists_linearIsometryEquiv_e2 {u₀ : R3} (hu : ‖u₀‖ = 1) :
    ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Q (stdBasisVec 2) = u₀ := by
  obtain ⟨e1, e2, h⟩ := exists_orthonormalPair_in_perp hu
  exact ⟨linearIsometryEquivOfPerpPair hu h, linearIsometryEquivOfPerpPair_e2 hu h⟩

lemma norm_uVec {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α : ℝ) :
    ‖(uVec e1 e2 α : R3)‖ = 1 := by
  rcases h with ⟨h1, h2, h12⟩
  have hsq : ‖(uVec e1 e2 α : R3)‖ ^ 2 = 1 := by
    rw [uVec, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have he1 : ‖(e1 : R3)‖ = 1 := h1
    have he2 : ‖(e2 : R3)‖ = 1 := h2
    have hinner : inner ℝ (Real.cos α • (e1 : R3)) (Real.sin α • (e2 : R3)) = 0 := by
      rw [inner_smul_left, inner_smul_right]
      have : inner ℝ (e1 : R3) (e2 : R3) = 0 := h12
      simp [this]
    rw [he1, he2, mul_one, mul_one, hinner, sq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hnonneg : 0 ≤ ‖(uVec e1 e2 α : R3)‖ := norm_nonneg _
  nlinarith

def uVecS2 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α : ℝ) : S2 :=
  ⟨(uVec e1 e2 α : R3), mem_sphere_zero_iff_norm.mpr (norm_uVec h α)⟩

lemma norm_piW_sq {w : R3} (hw : ‖w‖ = 1) (d : R3) :
    ‖piW w d‖ ^ 2 = ‖d‖ ^ 2 - (inner ℝ w d) ^ 2 := by
  have horth : inner ℝ ((piW w d : Perp w) : R3) (inner ℝ w d • w) = 0 := by
    rw [inner_smul_right]
    have hmem : ((piW w d : Perp w) : R3) ∈ Perp w := (piW w d).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    simp [hmem]
  have hdecomp : d = ((piW w d : Perp w) : R3) + inner ℝ w d • w := by
    have hsub : d - ((piW w d : Perp w) : R3) ∈ (Perp w)ᗮ := by
      simp [piW]
    rw [Submodule.orthogonal_orthogonal] at hsub
    rw [Submodule.mem_span_singleton] at hsub
    rcases hsub with ⟨c, hc⟩
    have hc_eq : c = inner ℝ w d := by
      have h1 : inner ℝ w (d - ((piW w d : Perp w) : R3)) = inner ℝ w (c • w) := by rw [hc]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at h1
      have h2 : inner ℝ w ((piW w d : Perp w) : R3) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (piW w d).2
      linarith
    rw [hc_eq] at hc
    rw [hc]
    abel
  have hsq : ‖d‖ ^ 2 = ‖((piW w d : Perp w) : R3)‖ ^ 2 + ‖inner ℝ w d • w‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth]
    ring
  rw [norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs] at hsq
  have hnorm_coe : ‖((piW w d : Perp w) : R3)‖ = ‖piW w d‖ := rfl
  rw [hnorm_coe] at hsq
  linarith

end

end Hadwiger3D

end

/- Background · SphericalCoords -/
section

open Set Metric MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D

noncomputable section

def sphericalPt (ψ ϕ : ℝ) : R3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.sin ψ * Real.cos ϕ, Real.sin ψ * Real.sin ϕ, Real.cos ψ]

@[simp]
lemma sphericalPt_zero (ψ ϕ : ℝ) : sphericalPt ψ ϕ 0 = Real.sin ψ * Real.cos ϕ := rfl

@[simp]
lemma sphericalPt_one (ψ ϕ : ℝ) : sphericalPt ψ ϕ 1 = Real.sin ψ * Real.sin ϕ := rfl

@[simp]
lemma sphericalPt_two (ψ ϕ : ℝ) : sphericalPt ψ ϕ 2 = Real.cos ψ := rfl

lemma norm_sphericalPt (ψ ϕ : ℝ) : ‖sphericalPt ψ ϕ‖ = 1 := by
  have hsq : ‖sphericalPt ψ ϕ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphericalPt_zero, sphericalPt_one, sphericalPt_two, Real.norm_eq_abs, sq_abs]
    have h1 := Real.sin_sq_add_cos_sq ϕ
    have h2 := Real.sin_sq_add_cos_sq ψ
    nlinarith
  have hnonneg : 0 ≤ ‖sphericalPt ψ ϕ‖ := norm_nonneg _
  nlinarith

def sphericalPtS2 (ψ ϕ : ℝ) : S2 :=
  ⟨sphericalPt ψ ϕ, mem_sphere_zero_iff_norm.mpr (norm_sphericalPt ψ ϕ)⟩

@[simp]
lemma sphericalPtS2_coe (ψ ϕ : ℝ) : (sphericalPtS2 ψ ϕ : R3) = sphericalPt ψ ϕ := rfl

lemma continuous_sphericalPt : Continuous (fun p : ℝ × ℝ => sphericalPt p.1 p.2) := by
  unfold sphericalPt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · exact Real.continuous_cos.comp continuous_fst

lemma continuous_sphericalPtS2 : Continuous (fun p : ℝ × ℝ => sphericalPtS2 p.1 p.2) :=
  Continuous.subtype_mk continuous_sphericalPt _

private def sph3D (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * Real.sin (x 1) * Real.cos (x 2),
    x 0 * Real.sin (x 1) * Real.sin (x 2),
    x 0 * Real.cos (x 1)]

private def sphBox : Set (Fin 3 → ℝ) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
       x 2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)}

private def sphJacMat (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sin (x 1) * Real.cos (x 2),
     x 0 * Real.cos (x 1) * Real.cos (x 2),
     -(x 0 * Real.sin (x 1) * Real.sin (x 2));
     Real.sin (x 1) * Real.sin (x 2),
     x 0 * Real.cos (x 1) * Real.sin (x 2),
     x 0 * Real.sin (x 1) * Real.cos (x 2);
     Real.cos (x 1),
     -(x 0 * Real.sin (x 1)),
     0]

private def sphJac (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (sphJacMat x)).toContinuousLinearMap

private lemma det_sphJac (x : Fin 3 → ℝ) : (sphJac x).det = x 0 ^ 2 * Real.sin (x 1) := by
  change LinearMap.det (Matrix.toLin' (sphJacMat x)) = x 0 ^ 2 * Real.sin (x 1)
  rw [LinearMap.det_toLin', sphJacMat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  have hfac :
      Real.sin (x 1) * Real.cos (x 2) * (x 0 * Real.cos (x 1) * Real.sin (x 2)) * 0 -
        Real.sin (x 1) * Real.cos (x 2) * (x 0 * Real.sin (x 1) * Real.cos (x 2)) *
          -(x 0 * Real.sin (x 1)) -
        x 0 * Real.cos (x 1) * Real.cos (x 2) * (Real.sin (x 1) * Real.sin (x 2)) * 0 +
        x 0 * Real.cos (x 1) * Real.cos (x 2) * (x 0 * Real.sin (x 1) * Real.cos (x 2)) *
          Real.cos (x 1) +
        -(x 0 * Real.sin (x 1) * Real.sin (x 2)) * (Real.sin (x 1) * Real.sin (x 2)) *
          -(x 0 * Real.sin (x 1)) -
        -(x 0 * Real.sin (x 1) * Real.sin (x 2)) * (x 0 * Real.cos (x 1) * Real.sin (x 2)) *
          Real.cos (x 1) =
      x 0 ^ 2 * Real.sin (x 1) *
        ((Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2) *
          (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2)) := by
    ring
  rw [hfac, Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq]
  ring

private lemma hasFDerivAt_sph3D (x : Fin 3 → ℝ) : HasFDerivAt sph3D (sphJac x) x := by
  have hpi : sphJac x = ContinuousLinearMap.pi
      (fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) i).comp (sphJac x)) := by
    ext v i
    rfl
  rw [hpi, hasFDerivAt_pi]
  intro i
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) p0 x := p0.hasFDerivAt
  have hsin1 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.sin (y 1)) (Real.cos (x 1) • p1) x := by
    simpa [p1, Function.comp_def]
      using (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x p1.hasFDerivAt
  have hcos1 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.cos (y 1)) (-(Real.sin (x 1) • p1)) x := by
    simpa [p1, Function.comp_def] using
      (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x p1.hasFDerivAt
  have hsin2 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.sin (y 2)) (Real.cos (x 2) • p2) x := by
    simpa [p2, Function.comp_def]
      using (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x p2.hasFDerivAt
  have hcos2 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.cos (y 2)) (-(Real.sin (x 2) • p2)) x := by
    simpa [p2, Function.comp_def] using
      (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x p2.hasFDerivAt
  fin_cases i
  · change HasFDerivAt (fun y => sph3D y 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp (sphJac x)) x
    have h := (hp0.mul hsin1).mul hcos2
    have heq_f : (fun y : Fin 3 → ℝ => sph3D y 0) =
        ((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) *
          (fun y : Fin 3 → ℝ => Real.cos (y 2)) := by
      ext y; simp [sph3D]
    have hf : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp (sphJac x) =
        (((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) x) •
            -(Real.sin (x 2) • p2) +
          Real.cos (x 2) • (x 0 • Real.cos (x 1) • p1 + Real.sin (x 1) • p0) := by
      ext v
      simp [sphJac, sphJacMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, p0, p1, p2]
      ring
    rw [heq_f, hf]
    exact h
  · change HasFDerivAt (fun y => sph3D y 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (sphJac x)) x
    have h := (hp0.mul hsin1).mul hsin2
    have heq_f : (fun y : Fin 3 → ℝ => sph3D y 1) =
        ((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) *
          (fun y : Fin 3 → ℝ => Real.sin (y 2)) := by
      ext y; simp [sph3D]
    have hf : (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (sphJac x) =
        (((fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.sin (y 1))) x) •
            (Real.cos (x 2) • p2) +
          Real.sin (x 2) • (x 0 • Real.cos (x 1) • p1 + Real.sin (x 1) • p0) := by
      ext v
      simp [sphJac, sphJacMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, p0, p1, p2]
      ring
    rw [heq_f, hf]
    exact h
  · change HasFDerivAt (fun y => sph3D y 2)
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp (sphJac x)) x
    have h := hp0.mul hcos1
    have heq_f : (fun y : Fin 3 → ℝ => sph3D y 2) =
        (fun y : Fin 3 → ℝ => y 0) * (fun y : Fin 3 → ℝ => Real.cos (y 1)) := by
      ext y; simp [sph3D]
    have hf : (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp (sphJac x) =
        x 0 • -(Real.sin (x 1) • p1) + Real.cos (x 1) • p0 := by
      ext v
      simp [sphJac, sphJacMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, p0, p1]
      ring
    rw [heq_f, hf]
    exact h

private lemma injOn_sph3D : Set.InjOn sph3D sphBox := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, hx1, hx2⟩
  rcases hy with ⟨hy0, hy1, hy2⟩
  have h0 : x 0 * Real.sin (x 1) * Real.cos (x 2) = y 0 * Real.sin (y 1) * Real.cos (y 2) :=
    congr_fun hxy 0
  have h1 : x 0 * Real.sin (x 1) * Real.sin (x 2) = y 0 * Real.sin (y 1) * Real.sin (y 2) :=
    congr_fun hxy 1
  have h2 : x 0 * Real.cos (x 1) = y 0 * Real.cos (y 1) :=
    congr_fun hxy 2
  have hr_sq : x 0 ^ 2 = y 0 ^ 2 := by
    have hsum : ∀ z : Fin 3 → ℝ,
        (z 0 * Real.sin (z 1) * Real.cos (z 2)) ^ 2 +
        (z 0 * Real.sin (z 1) * Real.sin (z 2)) ^ 2 +
        (z 0 * Real.cos (z 1)) ^ 2 = z 0 ^ 2 := fun z => by
      have h1 :
          (z 0 * Real.sin (z 1) * Real.cos (z 2)) ^ 2 +
          (z 0 * Real.sin (z 1) * Real.sin (z 2)) ^ 2 +
          (z 0 * Real.cos (z 1)) ^ 2 =
          z 0 ^ 2 * (Real.sin (z 1) ^ 2 * (Real.sin (z 2) ^ 2 + Real.cos (z 2) ^ 2) +
            Real.cos (z 1) ^ 2) := by ring
      rw [h1, Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one]
    rw [← hsum x, ← hsum y, h0, h1, h2]
  have hr : x 0 = y 0 := by nlinarith [hx0.1, hy0.1]
  have hcos1 : Real.cos (x 1) = Real.cos (y 1) := by
    rw [hr] at h2
    exact mul_left_cancel₀ hy0.1.ne' h2
  have hψ : x 1 = y 1 :=
    Real.injOn_cos ⟨hx1.1.le, hx1.2.le⟩ ⟨hy1.1.le, hy1.2.le⟩ hcos1
  have hsin1_pos : 0 < Real.sin (y 1) := Real.sin_pos_of_pos_of_lt_pi hy1.1 hy1.2
  have hfac_ne : y 0 * Real.sin (y 1) ≠ 0 := mul_ne_zero hy0.1.ne' hsin1_pos.ne'
  rw [hr, hψ] at h0 h1
  have hcos2 : Real.cos (x 2) = Real.cos (y 2) := mul_left_cancel₀ hfac_ne h0
  have hsin2 : Real.sin (x 2) = Real.sin (y 2) := mul_left_cancel₀ hfac_ne h1
  have hϕ : x 2 = y 2 := by
    by_cases hxle : x 2 ≤ Real.pi
    · have hsx : 0 ≤ Real.sin (x 2) := Real.sin_nonneg_of_nonneg_of_le_pi hx2.1.le hxle
      have hyle : y 2 ≤ Real.pi := by
        by_contra hgt
        push Not at hgt
        have hsy : Real.sin (y 2) < 0 := by
          have : 0 < Real.sin (y 2 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hy2.2])
          rw [Real.sin_sub_pi] at this
          linarith
        linarith
      exact Real.injOn_cos ⟨hx2.1.le, hxle⟩ ⟨hy2.1.le, hyle⟩ hcos2
    · push Not at hxle
      have hsx : Real.sin (x 2) < 0 := by
        have : 0 < Real.sin (x 2 - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx2.2])
        rw [Real.sin_sub_pi] at this
        linarith
      have hygt : Real.pi < y 2 := by
        by_contra hle
        push Not at hle
        have hsy : 0 ≤ Real.sin (y 2) := Real.sin_nonneg_of_nonneg_of_le_pi hy2.1.le hle
        linarith
      have hcos' : Real.cos (2 * Real.pi - x 2) = Real.cos (2 * Real.pi - y 2) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos2]
      have heq := Real.injOn_cos
        ⟨by linarith [hx2.2], by linarith⟩ ⟨by linarith [hy2.2], by linarith⟩ hcos'
      linarith
  ext i
  fin_cases i
  · exact hr
  · exact hψ
  · exact hϕ

private lemma arccos_lt_pi_of_neg_one_lt {t : ℝ} (ht : -1 < t) : Real.arccos t < Real.pi :=
  lt_of_le_of_ne (Real.arccos_le_pi t) (mt Real.arccos_eq_pi.mp (not_le.mpr ht))

private lemma exists_sphericalPt_of_not_cut {u : S2} (hcut : ¬ (u.1 1 = 0 ∧ 0 ≤ u.1 0)) :
    ∃ ψ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ ϕ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      sphericalPt ψ ϕ = u.1 := by
  have hnorm : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
    have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have h2 : ‖u.1‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hxy_pos : 0 < u.1 0 ^ 2 + u.1 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : u.1 0 = 0 := by nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
    have h1 : u.1 1 = 0 := by nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)]
    exact hcut ⟨h1, by linarith⟩
  have hz_lt : u.1 2 ^ 2 < 1 := by linarith
  have hz1 : -1 < u.1 2 := by nlinarith
  have hz2 : u.1 2 < 1 := by nlinarith
  set ψ : ℝ := Real.arccos (u.1 2)
  have hψ_mem : ψ ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨Real.arccos_pos.mpr hz2, arccos_lt_pi_of_neg_one_lt hz1⟩
  have hcosψ : Real.cos ψ = u.1 2 := Real.cos_arccos hz1.le hz2.le
  have hsinψ_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_mem.1 hψ_mem.2
  have hsinψ_sq : Real.sin ψ ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := by
    have := Real.sin_sq_add_cos_sq ψ
    rw [hcosψ] at this
    linarith
  set a : ℝ := u.1 0 / Real.sin ψ
  set b : ℝ := u.1 1 / Real.sin ψ
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    field_simp [hsinψ_pos.ne']
    linarith
  have hab_cut : ¬ (b = 0 ∧ 0 ≤ a) := by
    rintro ⟨hb, ha⟩
    have hu1 : u.1 1 = 0 := by
      have : u.1 1 = b * Real.sin ψ := by dsimp [b]; field_simp [hsinψ_pos.ne']
      rw [hb, zero_mul] at this
      exact this
    have hu0 : 0 ≤ u.1 0 := by
      have : u.1 0 = a * Real.sin ψ := by dsimp [a]; field_simp [hsinψ_pos.ne']
      rw [this]
      exact mul_nonneg ha hsinψ_pos.le
    exact hcut ⟨hu1, hu0⟩
  have hϕ_ex : ∃ ϕ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), Real.cos ϕ = a ∧ Real.sin ϕ = b := by
    rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · have ha_lt : a ^ 2 < 1 := by nlinarith [sq_pos_of_neg hb_neg]
      have ha1 : -1 < a := by nlinarith
      have ha2 : a < 1 := by nlinarith
      refine ⟨2 * Real.pi - Real.arccos a, ?_, ?_, ?_⟩
      · have h1 : 0 < Real.arccos a := Real.arccos_pos.mpr ha2
        have h2 : Real.arccos a < Real.pi := arccos_lt_pi_of_neg_one_lt ha1
        exact ⟨by linarith, by linarith⟩
      · rw [Real.cos_two_pi_sub, Real.cos_arccos ha1.le ha2.le]
      · rw [Real.sin_two_pi_sub, Real.sin_arccos]
        have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg hb_neg, neg_neg]
    · have ha_sq : a ^ 2 = 1 := by rw [hb_zero] at hab; linarith
      have ha_neg : a < 0 := by
        by_contra hge
        push Not at hge
        exact hab_cut ⟨hb_zero, hge⟩
      have ha_eq : a = -1 := by nlinarith
      refine ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · rw [Real.cos_pi, ha_eq]
      · rw [Real.sin_pi, hb_zero]
    · have ha_lt : a ^ 2 < 1 := by nlinarith [sq_pos_of_pos hb_pos]
      have ha1 : -1 < a := by nlinarith
      have ha2 : a < 1 := by nlinarith
      refine ⟨Real.arccos a, ?_, ?_, ?_⟩
      · have h1 : 0 < Real.arccos a := Real.arccos_pos.mpr ha2
        have h2 : Real.arccos a < Real.pi := arccos_lt_pi_of_neg_one_lt ha1
        exact ⟨h1, by linarith [Real.pi_pos]⟩
      · exact Real.cos_arccos ha1.le ha2.le
      · rw [Real.sin_arccos]
        have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq hb_pos.le]
  rcases hϕ_ex with ⟨ϕ, hϕ_mem, hcosϕ, hsinϕ⟩
  refine ⟨ψ, hψ_mem, ϕ, hϕ_mem, ?_⟩
  ext i
  fin_cases i
  · simp [sphericalPt, hcosϕ, a, mul_div_cancel₀ _ hsinψ_pos.ne']
  · simp [sphericalPt, hsinϕ, b, mul_div_cancel₀ _ hsinψ_pos.ne']
  · simp [sphericalPt, hcosψ]

def sphMeasure : Measure (ℝ × ℝ) :=
  ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
    (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))).withDensity
      (fun p => ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi)))

def sphMap : ℝ × ℝ → S2 := fun p => sphericalPtS2 p.2 p.1

lemma continuous_sphMap : Continuous sphMap :=
  Continuous.subtype_mk (continuous_sphericalPt.comp continuous_swap) _

private def fin3ToProd : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((@MeasurableEquiv.finTwoArrow ℝ _).trans MeasurableEquiv.prodComm))

private lemma fin3ToProd_apply (x : Fin 3 → ℝ) :
    fin3ToProd x = (x 0, (x 2, x 1)) := by
  simp [fin3ToProd, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  rfl

private lemma volume_preserving_fin3ToProd :
    MeasurePreserving fin3ToProd (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  unfold fin3ToProd
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((@MeasurableEquiv.finTwoArrow ℝ _).trans MeasurableEquiv.prodComm))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    (MeasurePreserving.id volume).prod
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
        (volume_preserving_finTwoArrow ℝ))
  exact h2.comp h1

private lemma lintegral_sq_Ioo_zero_one :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((continuous_pow 2).intervalIntegrable 0 1).1]
  · rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)

theorem measurePreserving_sphMap : MeasurePreserving sphMap sphMeasure σSphere := by
  refine ⟨continuous_sphMap.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply continuous_sphMap.measurable hA]
  unfold σSphere
  rw [smul_apply, smul_eq_mul, toSphere_univ_R3, Measure.toSphere_apply' _ hA,
    finrank_euclideanSpace_fin]
  let N : Set R3 := {v : R3 | v 1 = 0 ∧ 0 ≤ v 0}
  have hN0 : (volume : Measure R3) N = 0 := by
    have hsub : N ⊆ (Perp (stdBasisVec 1) : Set R3) := by
      intro v hv
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_stdBasisVec]
      exact hv.1
    have hneTop : Perp (stdBasisVec 1) ≠ ⊤ := by
      intro htop
      have hmem : stdBasisVec 1 ∈ Perp (stdBasisVec 1) := htop ▸ Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_stdBasisVec] at hmem
      simp [stdBasisVec] at hmem
    exact measure_mono_null hsub (Measure.addHaar_submodule volume _ hneTop)
  let sA : Set (Fin 3 → ℝ) := {x | x ∈ sphBox ∧ sphericalPtS2 (x 1) (x 2) ∈ A}
  have hsA_meas : MeasurableSet sA := by
    have hbox : MeasurableSet sphBox := by
      exact (IsOpen.measurableSet ((isOpen_Ioo.preimage (continuous_apply 0)).inter
        ((isOpen_Ioo.preimage (continuous_apply 1)).inter
          (isOpen_Ioo.preimage (continuous_apply 2)))))
    have hproj12 : Measurable (fun x : Fin 3 → ℝ => (x 1, x 2)) :=
      (measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))
    have hmeas_pt : Measurable (fun x : Fin 3 → ℝ => sphericalPtS2 (x 1) (x 2)) := by
      have heq : (fun x : Fin 3 → ℝ => sphericalPtS2 (x 1) (x 2)) =
          (fun p : ℝ × ℝ => sphericalPtS2 p.1 p.2) ∘ (fun x : Fin 3 → ℝ => (x 1, x 2)) := rfl
      rw [heq]
      exact continuous_sphericalPtS2.measurable.comp hproj12
    exact hbox.inter (hmeas_pt hA)
  have hImg :
      (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' A)) \ N =
        WithLp.toLp 2 '' (sph3D '' sA) := by
    ext v
    constructor
    · rintro ⟨⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩, hvN⟩
      have hcut : ¬ (u.1 1 = 0 ∧ 0 ≤ u.1 0) := by
        rintro ⟨h1, h0⟩
        apply hvN
        refine ⟨by simp [h1], mul_nonneg hr.1.le h0⟩
      obtain ⟨ψ, hψ, ϕ, hϕ, hpt⟩ := exists_sphericalPt_of_not_cut hcut
      refine ⟨sph3D ![r, ψ, ϕ], ⟨![r, ψ, ϕ], ⟨⟨hr, hψ, hϕ⟩, ?_⟩, rfl⟩, ?_⟩
      · have hS2 : sphericalPtS2 ψ ϕ = u := Subtype.ext hpt
        simpa [hS2] using hu
      · rw [← hpt]
        ext i
        fin_cases i <;> simp [sph3D, sphericalPt, mul_assoc]
    · rintro ⟨_, ⟨x, ⟨⟨hx0, hx1, hx2⟩, hxA⟩, rfl⟩, rfl⟩
      have hvec : WithLp.toLp 2 (sph3D x) = x 0 • (sphericalPtS2 (x 1) (x 2) : R3) := by
        ext i
        fin_cases i <;> simp [sph3D, sphericalPtS2, sphericalPt, mul_assoc]
      refine ⟨⟨x 0, hx0, (sphericalPtS2 (x 1) (x 2) : R3),
        ⟨sphericalPtS2 (x 1) (x 2), hxA, rfl⟩, hvec.symm⟩, ?_⟩
      rintro ⟨h1, h0⟩
      simp only [sph3D, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h0
      have hsin1 : 0 < Real.sin (x 1) := Real.sin_pos_of_pos_of_lt_pi hx1.1 hx1.2
      have hsin2 : Real.sin (x 2) = 0 := by
        have hfac : x 0 * Real.sin (x 1) ≠ 0 := mul_ne_zero hx0.1.ne' hsin1.ne'
        exact (mul_eq_zero.mp h1).resolve_left hfac
      have hx2_eq : x 2 = Real.pi := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Real.sin_pos_of_pos_of_lt_pi hx2.1 hlt).ne' hsin2
        · have : 0 < Real.sin (x 2 - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx2.2])
          rw [Real.sin_sub_pi] at this
          linarith
      rw [hx2_eq, Real.cos_pi] at h0
      nlinarith [mul_pos hx0.1 hsin1]
  have hvol_eq :
      (volume : Measure R3) (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' A)) =
        (volume : Measure (Fin 3 → ℝ)) (sph3D '' sA) := by
    rw [← measure_sdiff_null hN0, hImg]
    have hmp := PiLp.volume_preserving_toLp (Fin 3)
    rw [← hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
    congr 1
    exact Set.preimage_image_eq _ (WithLp.equiv 2 (Fin 3 → ℝ)).symm.injective
  rw [hvol_eq]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hsA_meas
    (fun x _ => (hasFDerivAt_sph3D x).hasFDerivWithinAt)
    (injOn_sph3D.mono (fun _ hx => hx.1))]
  have hJac_eq :
      ∫⁻ x in sA, ENNReal.ofReal |(sphJac x).det| ∂volume =
        ∫⁻ x in sA, ENNReal.ofReal (x 0 ^ 2) * ENNReal.ofReal (Real.sin (x 1)) ∂volume := by
    refine setLIntegral_congr_fun hsA_meas (fun x hx => ?_)
    rw [det_sphJac]
    have hsin : 0 ≤ Real.sin (x 1) :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1.2.1.1 hx.1.2.1.2).le
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hsin), ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hJac_eq]
  let B : Set (ℝ × ℝ) :=
    (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi) ∩ sphMap ⁻¹' A
  have hB_meas : MeasurableSet B :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter (continuous_sphMap.measurable hA)
  have hsA_pre : sA = fin3ToProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B) := by
    ext x
    simp only [sA, sphBox, B, sphMap, fin3ToProd_apply, Set.mem_preimage, Set.mem_prod,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hsA_pre]
  have hlint_prod :
      ∫⁻ x in fin3ToProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B),
        ENNReal.ofReal (x 0 ^ 2) * ENNReal.ofReal (Real.sin (x 1)) ∂volume =
      ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ B,
        ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (Real.sin q.2.2)
          ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    have := volume_preserving_fin3ToProd.setLIntegral_comp_preimage_emb
      fin3ToProd.measurableEmbedding
      (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (Real.sin q.2.2))
      (Set.Ioo (0 : ℝ) 1 ×ˢ B)
    simpa [fin3ToProd_apply] using this
  rw [hlint_prod, ← Measure.prod_restrict]
  have hprod_mul := lintegral_prod_mul
    (μ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
    (ν := ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict B)
    (f := fun r : ℝ => ENNReal.ofReal (r ^ 2))
    (g := fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.2))
    ((measurable_id.pow_const 2).ennreal_ofReal.aemeasurable)
    ((Real.continuous_sin.comp continuous_snd).measurable.ennreal_ofReal.aemeasurable)
  rw [hprod_mul, lintegral_sq_Ioo_zero_one]
  have h3 : ((3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [← mul_assoc ((3 : ℕ) : ℝ≥0∞), h3, one_mul]
  unfold sphMeasure
  rw [withDensity_apply _ (continuous_sphMap.measurable hA)]
  rw [Measure.prod_restrict, Measure.restrict_restrict (continuous_sphMap.measurable hA)]
  have hB_eq : sphMap ⁻¹' A ∩ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi = B :=
    Set.inter_comm _ _
  rw [hB_eq, ← lintegral_const_mul]
  · refine setLIntegral_congr_fun hB_meas (fun p hp => ?_)
    have h4pi : 0 < 4 * Real.pi := by positivity
    have hsin : 0 ≤ Real.sin p.2 := (Real.sin_pos_of_pos_of_lt_pi hp.1.2.1 hp.1.2.2).le
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr h4pi.le),
      ENNReal.ofReal_inv_of_pos h4pi]
  · exact (Real.continuous_sin.comp continuous_snd).measurable.ennreal_ofReal

theorem lintegral_σSphere_eq_spherical {g : S2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u : S2, g u ∂σSphere =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ *
        ∫⁻ ϕ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi,
            g (sphericalPtS2 ψ ϕ) * ENNReal.ofReal (Real.sin ψ) := by
  rw [← measurePreserving_sphMap.map_eq, lintegral_map hg continuous_sphMap.measurable]
  unfold sphMeasure
  rw [lintegral_withDensity_eq_lintegral_mul]
  · rw [lintegral_prod]
    · rw [← lintegral_const_mul]
      · refine setLIntegral_congr_fun measurableSet_Ioo (fun ϕ _ => ?_)
        rw [← lintegral_const_mul]
        · refine setLIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
          have h4pi : 0 < 4 * Real.pi := by positivity
          have _hsin : 0 ≤ Real.sin ψ := (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le
          rw [Pi.mul_apply, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr h4pi.le),
            ENNReal.ofReal_inv_of_pos h4pi, sphMap]
          ring
        · exact ((hg.comp (continuous_sphericalPtS2.comp
            (continuous_id.prodMk continuous_const)).measurable).mul
            Real.continuous_sin.measurable.ennreal_ofReal)
      · exact Measurable.lintegral_prod_right'
          ((hg.comp continuous_sphMap.measurable).mul
            (Real.continuous_sin.comp continuous_snd).measurable.ennreal_ofReal)
    · exact (((Real.continuous_sin.comp continuous_snd).div_const
      (4 * Real.pi)).measurable.ennreal_ofReal.mul
        (hg.comp continuous_sphMap.measurable)).aemeasurable
  · exact ((Real.continuous_sin.comp continuous_snd).div_const
    (4 * Real.pi)).measurable.ennreal_ofReal
  · exact hg.comp continuous_sphMap.measurable

theorem integral_σSphere_eq_spherical {g : S2 → ℝ} (hg : Integrable g σSphere) :
    ∫ u : S2, g u ∂σSphere =
      (1 / (4 * Real.pi)) *
        ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..Real.pi,
            g (sphericalPtS2 ψ ϕ) * Real.sin ψ := by
  have hmap := measurePreserving_sphMap.map_eq
  rw [← hmap,
    integral_map continuous_sphMap.measurable.aemeasurable (hmap.symm ▸ hg.aestronglyMeasurable)]
  have hint_sph : Integrable (fun p : ℝ × ℝ => g (sphMap p)) sphMeasure := by
    change Integrable (g ∘ sphMap) sphMeasure
    exact (integrable_map_measure (hmap.symm ▸ hg.aestronglyMeasurable)
      continuous_sphMap.measurable.aemeasurable).mp (hmap.symm ▸ hg)
  have hdens_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi))) :=
    ((Real.continuous_sin.comp continuous_snd).div_const (4 * Real.pi)).measurable.ennreal_ofReal
  have hdens_lt : ∀ᵐ p ∂((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
      (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))),
      ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [sphMeasure, integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  have hint_prod :
      Integrable (fun p : ℝ × ℝ =>
        (ENNReal.ofReal (Real.sin p.2 / (4 * Real.pi))).toReal • g (sphMap p))
        ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :=
    (integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt).mp hint_sph
  rw [integral_prod _ hint_prod]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun ϕ _ => ?_)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
  have h4pi : 0 ≤ 4 * Real.pi := by positivity
  have hsin : 0 ≤ Real.sin ψ := (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le
  rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hsin h4pi), sphMap]
  ring

theorem integral_σSphere_eq_spherical_of_continuous {g : S2 → ℝ} (hg : Continuous g) :
    ∫ u : S2, g u ∂σSphere =
      (1 / (4 * Real.pi)) *
        ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..Real.pi,
            g (sphericalPtS2 ψ ϕ) * Real.sin ψ :=
  integral_σSphere_eq_spherical (hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace g))

end

end Hadwiger3D

end

/- Background · SphericalApplications -/
section

open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

lemma σSphere_zonal_eq {I : Set ℝ} (hI : MeasurableSet I) :
    σSphere {u : S2 | u.1 2 ∈ I} =
      ENNReal.ofReal (1 / 2) *
        ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' I, ENNReal.ofReal (Real.sin ψ) := by
  let A : Set S2 := {u : S2 | u.1 2 ∈ I}
  have hA : MeasurableSet A :=
    hI.preimage
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val).measurable
  rw [← lintegral_indicator_one hA]
  change ∫⁻ u : S2, A.indicator (fun _ => (1 : ℝ≥0∞)) u ∂σSphere = _
  rw [lintegral_σSphere_eq_spherical (measurable_const.indicator hA)]
  have hinner : ∀ ϕ : ℝ,
      ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi,
        A.indicator (fun _ => (1 : ℝ≥0∞)) (sphericalPtS2 ψ ϕ) * ENNReal.ofReal (Real.sin ψ) =
      ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' I, ENNReal.ofReal (Real.sin ψ) := by
    intro ϕ
    rw [← lintegral_indicator (measurableSet_Ioo.inter (Real.continuous_cos.measurable hI))]
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext ψ
    by_cases hψ : ψ ∈ Set.Ioo (0 : ℝ) Real.pi
    · by_cases hcos : Real.cos ψ ∈ I
      · have hmem : sphericalPtS2 ψ ϕ ∈ A := by simpa [A] using hcos
        simp [hψ, hcos, hmem]
      · have hmem : sphericalPtS2 ψ ϕ ∉ A := by simpa [A] using hcos
        simp [hψ, hcos, hmem]
    · simp [hψ]
  simp_rw [hinner]
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
    mul_comm _ (ENNReal.ofReal (2 * Real.pi)), ← mul_assoc]
  congr 1
  have h4pi : 0 < 4 * Real.pi := by positivity
  rw [← ENNReal.ofReal_inv_of_pos h4pi, ← ENNReal.ofReal_mul (inv_nonneg.mpr h4pi.le)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  norm_num

lemma lintegral_sin_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∫⁻ ψ in Set.Ioo a b, ENNReal.ofReal (Real.sin ψ) =
      ENNReal.ofReal (Real.cos a - Real.cos b) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal (Real.continuous_sin.intervalIntegrable a b).1]
  · rw [← intervalIntegral.integral_of_le hab, integral_sin]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ hψ
    exact Real.sin_nonneg_of_nonneg_of_le_pi (le_trans ha hψ.1.le) (le_trans hψ.2 hb)

theorem σSphere_cap_height_eq {h : ℝ} (hh0 : 0 ≤ h) (hh2 : h ≤ 2) :
    σSphere {u : S2 | 1 - h ≤ u.1 2} = ENNReal.ofReal (h / 2) := by
  change σSphere {u : S2 | u.1 2 ∈ Set.Ici (1 - h)} = ENNReal.ofReal (h / 2)
  rw [σSphere_zonal_eq measurableSet_Ici]
  set c : ℝ := 1 - h
  have hc1 : -1 ≤ c := by dsimp [c]; linarith
  have hc2 : c ≤ 1 := by dsimp [c]; linarith
  set a : ℝ := Real.arccos c
  have ha0 : 0 ≤ a := Real.arccos_nonneg c
  have hapi : a ≤ Real.pi := Real.arccos_le_pi c
  have hset :
      (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) a := by
    have hsub1 : Set.Ioo (0 : ℝ) a ⊆ Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c := by
      intro ψ hψ
      refine ⟨⟨hψ.1, lt_of_lt_of_le hψ.2 hapi⟩, ?_⟩
      rw [Set.mem_preimage, Set.mem_Ici, ← Real.cos_arccos hc1 hc2]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hψ.1.le, (lt_of_lt_of_le hψ.2 hapi).le⟩
        ⟨ha0, hapi⟩ hψ.2.le
    have hsub2 : Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c ⊆ Set.Ioc (0 : ℝ) a := by
      intro ψ hψ
      refine ⟨hψ.1.1, ?_⟩
      have hcos : Real.cos a ≤ Real.cos ψ := by
        rw [Real.cos_arccos hc1 hc2]
        exact hψ.2
      by_contra hgt
      push Not at hgt
      have hlt := Real.strictAntiOn_cos ⟨ha0, hapi⟩ ⟨hψ.1.1.le, hψ.1.2.le⟩ hgt
      linarith
    have hae1 : (Set.Ioo (0 : ℝ) a : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub1 hx)
    have hae2a : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Ici c : Set ℝ) ≤ᵐ[volume]
        (Set.Ioc (0 : ℝ) a : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub2 hx)
    have heq : Set.Ioo (0 : ℝ) a =ᵐ[volume] Set.Ioc 0 a := Ioo_ae_eq_Ioc
    exact (hae2a.trans (heq.mono fun _ h => h.mpr)).antisymm hae1
  rw [Measure.restrict_congr_set hset, lintegral_sin_Ioo le_rfl ha0 hapi]
  rw [Real.cos_zero, Real.cos_arccos hc1 hc2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  dsimp [c]
  ring

theorem σSphere_cap_eq (u₀ : S2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} = ENNReal.ofReal (δ ^ 2 / 4) := by
  have hu₀ : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hu₀
  rw [← σSphere_preimage_sphereMap Q]
  have hpre :
      sphereMap Q ⁻¹' {u : S2 | dist u.1 u₀.1 ≤ δ} =
        {u : S2 | 1 - δ ^ 2 / 2 ≤ u.1 2} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sphereMap_coe]
    have hdist : dist (Q u.1) u₀.1 = ‖u.1 - stdBasisVec 2‖ := by
      rw [← hQ, dist_eq_norm, ← map_sub, Q.norm_map]
    rw [hdist]
    have hnorm_u : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsq : ‖u.1 - stdBasisVec 2‖ ^ 2 = 2 - 2 * u.1 2 := by
      rw [norm_sub_sq_real, hnorm_u, norm_stdBasisVec, inner_stdBasisVec_right]
      ring
    constructor
    · intro hle
      have hle2 : ‖u.1 - stdBasisVec 2‖ ^ 2 ≤ δ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u.1 - stdBasisVec 2)]) hle
      linarith
    · intro hge
      have hle2 : ‖u.1 - stdBasisVec 2‖ ^ 2 ≤ δ ^ 2 := by linarith
      nlinarith [norm_nonneg (u.1 - stdBasisVec 2)]
  rw [hpre, σSphere_cap_height_eq (by positivity) (by nlinarith)]
  congr 1
  ring

theorem σSphere_band_eq {v : R3} (hv : ‖v‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    σSphere {u : S2 | |inner ℝ v u.1| ≤ ε} = ENNReal.ofReal ε := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hv
  rw [← σSphere_preimage_sphereMap Q]
  have hpre :
      sphereMap Q ⁻¹' {u : S2 | |inner ℝ v u.1| ≤ ε} =
        {u : S2 | u.1 2 ∈ Set.Icc (-ε) ε} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sphereMap_coe, Set.mem_Icc]
    have hinner : inner ℝ v (Q u.1) = u.1 2 := by
      rw [← hQ, Q.inner_map_map, inner_stdBasisVec]
    rw [hinner, abs_le]
  rw [hpre, σSphere_zonal_eq measurableSet_Icc]
  set a : ℝ := Real.arccos ε
  have ha0 : 0 ≤ a := Real.arccos_nonneg ε
  have ha_half : a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hε0
  have ha_le : a ≤ Real.pi - a := by linarith
  have hpi_sub_le : Real.pi - a ≤ Real.pi := by linarith
  have hset :
      (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) =ᵐ[volume]
        Set.Ioo a (Real.pi - a) := by
    have hsub1 : Set.Ioo a (Real.pi - a) ⊆
        Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε := by
      intro ψ hψ
      have hψ0 : 0 < ψ := lt_of_le_of_lt ha0 hψ.1
      have hψpi : ψ < Real.pi := lt_of_lt_of_le hψ.2 hpi_sub_le
      refine ⟨⟨hψ0, hψpi⟩, ?_, ?_⟩
      · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨hψ0.le, hψpi.le⟩
          ⟨by linarith, hpi_sub_le⟩ hψ.2.le
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at h1
        exact h1
      · have h2 := Real.strictAntiOn_cos.antitoneOn ⟨ha0, by linarith⟩
          ⟨hψ0.le, hψpi.le⟩ hψ.1.le
        rw [Real.cos_arccos (by linarith) hε1] at h2
        exact h2
    have hsub2 : Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε ⊆
        Set.Icc a (Real.pi - a) := by
      intro ψ hψ
      constructor
      · by_contra hlt
        push Not at hlt
        have := Real.strictAntiOn_cos ⟨hψ.1.1.le, hψ.1.2.le⟩ ⟨ha0, by linarith⟩ hlt
        rw [Real.cos_arccos (by linarith) hε1] at this
        linarith [hψ.2.2]
      · by_contra hgt
        push Not at hgt
        have := Real.strictAntiOn_cos ⟨by linarith, hpi_sub_le⟩ ⟨hψ.1.1.le, hψ.1.2.le⟩ hgt
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at this
        linarith [hψ.2.1]
    have hae1 : (Set.Ioo a (Real.pi - a) : Set ℝ) ≤ᵐ[volume]
        (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub1 hx)
    have hae2a : (Set.Ioo (0 : ℝ) Real.pi ∩ Real.cos ⁻¹' Set.Icc (-ε) ε : Set ℝ) ≤ᵐ[volume]
        (Set.Icc a (Real.pi - a) : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub2 hx)
    have heq : Set.Ioo a (Real.pi - a) =ᵐ[volume] Set.Icc a (Real.pi - a) :=
      Ioo_ae_eq_Icc
    exact (hae2a.trans (heq.mono fun _ h => h.mpr)).antisymm hae1
  rw [Measure.restrict_congr_set hset, lintegral_sin_Ioo ha0 ha_le hpi_sub_le]
  rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

theorem integral_abs_inner_σSphere {v : R3} (hv : ‖v‖ = 1) :
    ∫ u : S2, |inner ℝ v u.1| ∂σSphere = 1 / 2 := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hv
  rw [← integral_comp_sphereMap Q]
  have hsimp : (fun u : S2 => |inner ℝ v (sphereMap Q u).1|) = fun u : S2 => |u.1 2| := by
    ext u
    simp only [sphereMap_coe]
    rw [← hQ, Q.inner_map_map, inner_stdBasisVec]
  rw [hsimp]
  have hcont : Continuous (fun u : S2 => |u.1 2|) :=
    continuous_abs.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)
  rw [integral_σSphere_eq_spherical_of_continuous hcont]
  have hinner : ∫ ψ in (0 : ℝ)..Real.pi, |Real.cos ψ| * Real.sin ψ = 1 := by
    have hcont_int : Continuous (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ) :=
      (continuous_abs.comp Real.continuous_cos).mul Real.continuous_sin
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable 0 (Real.pi / 2))
      (hcont_int.intervalIntegrable (Real.pi / 2) Real.pi)]
    have h1 : ∫ ψ in (0 : ℝ)..(Real.pi / 2), |Real.cos ψ| * Real.sin ψ = 1 / 2 := by
      have hcongr : Set.EqOn (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ)
          (fun ψ : ℝ => Real.cos ψ * Real.sin ψ) (Set.uIcc 0 (Real.pi / 2)) := by
        intro ψ hψ
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hψ
        dsimp only
        rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hψ.1], hψ.2⟩)]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * Real.cos t ^ 2)
            (Real.cos ψ * Real.sin ψ) ψ := by
        intro ψ _
        have h := ((Real.hasDerivAt_cos ψ).mul (Real.hasDerivAt_cos ψ)).const_mul (-(1 / 2 : ℝ))
        have hf : (fun t : ℝ => -(1 / 2 : ℝ) * ((Real.cos * Real.cos) t)) =
            (fun t : ℝ => -(1 / 2 : ℝ) * Real.cos t ^ 2) := by
          ext t; simp only [Pi.mul_apply]; ring
        have hdf : -(1 / 2 : ℝ) * (-Real.sin ψ * Real.cos ψ + Real.cos ψ * -Real.sin ψ) =
            Real.cos ψ * Real.sin ψ := by ring
        rwa [hf, hdf] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two, Real.cos_zero]
    have h2 : ∫ ψ in (Real.pi / 2)..Real.pi, |Real.cos ψ| * Real.sin ψ = 1 / 2 := by
      have hcongr : Set.EqOn (fun ψ : ℝ => |Real.cos ψ| * Real.sin ψ)
          (fun ψ : ℝ => -(Real.cos ψ * Real.sin ψ)) (Set.uIcc (Real.pi / 2) Real.pi) := by
        intro ψ hψ
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hψ
        have hcos_le : Real.cos ψ ≤ 0 := by
          have := Real.cos_nonneg_of_mem_Icc (x := Real.pi - ψ)
            ⟨by linarith [Real.pi_pos, hψ.2], by linarith [Real.pi_pos, hψ.1]⟩
          rw [Real.cos_pi_sub] at this
          linarith
        dsimp only
        rw [abs_of_nonpos hcos_le]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ ψ ∈ Set.uIcc (Real.pi / 2) Real.pi,
          HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.cos t ^ 2)
            (-(Real.cos ψ * Real.sin ψ)) ψ := by
        intro ψ _
        have h := ((Real.hasDerivAt_cos ψ).mul (Real.hasDerivAt_cos ψ)).const_mul (1 / 2 : ℝ)
        have hf : (fun t : ℝ => (1 / 2 : ℝ) * ((Real.cos * Real.cos) t)) =
            (fun t : ℝ => (1 / 2 : ℝ) * Real.cos t ^ 2) := by
          ext t; simp only [Pi.mul_apply]; ring
        have hdf : (1 / 2 : ℝ) * (-Real.sin ψ * Real.cos ψ + Real.cos ψ * -Real.sin ψ) =
            -(Real.cos ψ * Real.sin ψ) := by ring
        rwa [hf, hdf] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.mul Real.continuous_sin).neg.intervalIntegrable _ _)]
      simp [Real.cos_pi_div_two, Real.cos_pi]
    linarith
  simp only [sphericalPtS2_coe, sphericalPt_two, hinner]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  norm_num

theorem expect_norm_piXi_eq_pi_div_four (v : R3) :
    ∫ ξ : S2, ‖piW ξ.1 v‖ ∂σSphere = (Real.pi / 4) * ‖v‖ := by
  by_cases hv0 : v = 0
  · subst hv0
    simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u₀ : R3 := ‖v‖⁻¹ • v
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hu₀_norm
    have hv_eq : v = ‖v‖ • u₀ := by
      simp [u₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    rw [← integral_comp_sphereMap Q]
    have hcont : Continuous (fun u : S2 => ‖piW (sphereMap Q u).1 v‖) := by
      have hfn : (fun u : S2 => ‖piW (sphereMap Q u).1 v‖) =
          fun u : S2 => Real.sqrt (‖v‖ ^ 2 - (inner ℝ (Q u.1) v) ^ 2) := by
        ext u
        have h1 : ‖Q u.1‖ = 1 := by rw [Q.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2
        change ‖piW (Q u.1) v‖ = Real.sqrt (‖v‖ ^ 2 - (inner ℝ (Q u.1) v) ^ 2)
        rw [← norm_piW_sq h1 v, Real.sqrt_sq (norm_nonneg _)]
      rw [hfn]
      exact Real.continuous_sqrt.comp
        (continuous_const.sub
          (((Q.continuous.comp continuous_subtype_val).inner continuous_const).pow 2))
    rw [integral_σSphere_eq_spherical_of_continuous hcont]
    have hinner : ∀ ϕ : ℝ,
        ∫ ψ in (0 : ℝ)..Real.pi, ‖piW (sphereMap Q (sphericalPtS2 ψ ϕ)).1 v‖ * Real.sin ψ =
          ‖v‖ * (Real.pi / 2) := by
      intro ϕ
      have hcongr :
          ∫ ψ in (0 : ℝ)..Real.pi, ‖piW (sphereMap Q (sphericalPtS2 ψ ϕ)).1 v‖ * Real.sin ψ =
          ∫ ψ in (0 : ℝ)..Real.pi, ‖v‖ * Real.sin ψ ^ 2 := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
        have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
        have hQnorm : ‖Q (sphericalPt ψ ϕ)‖ = 1 := by rw [Q.norm_map, norm_sphericalPt]
        have hsq := norm_piW_sq hQnorm v
        have hin : inner ℝ (Q (sphericalPt ψ ϕ)) v = ‖v‖ * Real.cos ψ := by
          conv_lhs => rw [hv_eq]
          rw [inner_smul_right, ← hQ, Q.inner_map_map, inner_stdBasisVec_right, sphericalPt_two]
        change ‖piW (Q (sphericalPt ψ ϕ)) v‖ * Real.sin ψ = ‖v‖ * Real.sin ψ ^ 2
        have hsq2 : ‖piW (Q (sphericalPt ψ ϕ)) v‖ ^ 2 = (‖v‖ * Real.sin ψ) ^ 2 := by
          rw [hsq, hin]
          nlinarith [Real.sin_sq_add_cos_sq ψ]
        have hnorm_eq : ‖piW (Q (sphericalPt ψ ϕ)) v‖ = ‖v‖ * Real.sin ψ := by
          nlinarith [norm_nonneg (piW (Q (sphericalPt ψ ϕ)) v), mul_nonneg hv_pos.le hsin_pos.le]
        rw [hnorm_eq]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_sq]
      simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]

end

end Hadwiger3D

end

/- Background · Sym3 -/
section

open Set Metric Finset
open scoped Topology

namespace Hadwiger3D

noncomputable section

abbrev Mat3 := EuclideanSpace ℝ (Fin 3 × Fin 3)

def toMat (M : Mat3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => M (i, j)

def ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => M p.1 p.2)

def matOne : Mat3 := ofMat 1

def matDet (M : Mat3) : ℝ := (toMat M).det

def matTrace (M : Mat3) : ℝ := (toMat M).trace

def matApply (M : Mat3) : R3 →L[ℝ] R3 :=
  (Matrix.toEuclideanLin (toMat M)).toContinuousLinearMap

def rankOne (v : R3) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => v p.1 * v p.2)

@[simp] lemma toMat_ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : toMat (ofMat M) = M := by
  ext i j; rfl

@[simp] lemma ofMat_toMat (M : Mat3) : ofMat (toMat M) = M := by
  ext ⟨i, j⟩; rfl

lemma toMat_zero : toMat 0 = 0 := by ext i j; rfl

lemma toMat_add (M N : Mat3) : toMat (M + N) = toMat M + toMat N := by ext i j; rfl

lemma toMat_sub (M N : Mat3) : toMat (M - N) = toMat M - toMat N := by ext i j; rfl

lemma toMat_smul (c : ℝ) (M : Mat3) : toMat (c • M) = c • toMat M := by ext i j; rfl

lemma toMat_matOne : toMat matOne = 1 := toMat_ofMat 1

lemma matApply_apply_coord (M : Mat3) (x : R3) (i : Fin 3) :
    (matApply M x) i = ∑ j : Fin 3, M (i, j) * x j := by
  simp [matApply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, toMat]

lemma matApply_zero (x : R3) : matApply 0 x = 0 := by
  ext i; simp [matApply_apply_coord]

lemma matApply_matOne (x : R3) : matApply matOne x = x := by
  ext i; rw [matApply_apply_coord]; simp [matOne, ofMat, Matrix.one_apply]

lemma matApply_add (M N : Mat3) (x : R3) :
    matApply (M + N) x = matApply M x + matApply N x := by
  ext i
  simp only [matApply_apply_coord, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma matApply_smul (c : ℝ) (M : Mat3) (x : R3) :
    matApply (c • M) x = c • matApply M x := by
  ext i
  simp only [matApply_apply_coord, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma matApply_sum {ι : Type*} (s : Finset ι) (f : ι → Mat3) (x : R3) :
    matApply (∑ a ∈ s, f a) x = ∑ a ∈ s, matApply (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matApply_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matApply_add, ih]

lemma matApply_rankOne (v x : R3) :
    matApply (rankOne v) x = inner ℝ v x • v := by
  ext i
  rw [matApply_apply_coord, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
  change ∑ j : Fin 3, (v i * v j) * x j = (∑ j : Fin 3, x j * v j) * v i
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma rankOne_neg (v : R3) : rankOne (-v) = rankOne v := by
  ext ⟨i, j⟩
  change (-v i) * (-v j) = v i * v j
  ring

lemma rankOne_eq_iff {u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rankOne u = rankOne v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hinner_sq : (inner ℝ u v) ^ 2 = 1 := by
      have hcoord : ∀ i j : Fin 3, u i * u j = v i * v j := fun i j =>
        congr_arg (fun M : Mat3 => M (i, j)) h
      have hu2 : ∑ i : Fin 3, (u i) ^ 2 = 1 := by
        have := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 => ℝ) u
        rw [hu, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      have hv2 : ∑ j : Fin 3, (v j) ^ 2 = 1 := by
        have := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 => ℝ) v
        rw [hv, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      rw [PiLp.inner_apply]
      calc (∑ i : Fin 3, v i * u i) ^ 2
          = ∑ i : Fin 3, ∑ j : Fin 3, (v i * u i) * (v j * u j) := by
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin 3, ∑ j : Fin 3, (u i * u j) * (v i * v j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin 3, ∑ j : Fin 3, (v i) ^ 2 * (v j) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hcoord i j]; ring
        _ = (∑ i : Fin 3, (v i) ^ 2) * (∑ j : Fin 3, (v j) ^ 2) := by
              rw [Finset.sum_mul]
              exact (Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _).symm
        _ = 1 := by rw [hv2, mul_one]
    have habs : inner ℝ u v = 1 ∨ inner ℝ u v = -1 := sq_eq_one_iff.mp hinner_sq
    rcases habs with hp | hm
    · left
      have hsq : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hv, hp]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · right
      have hsq : ‖u + v‖ ^ 2 = 0 := by rw [norm_add_sq_real, hu, hv, hm]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro (rfl | rfl)
    · rfl
    · exact rankOne_neg v

lemma matApply_mul (M N : Mat3) (x : R3) :
    matApply (ofMat (toMat M * toMat N)) x = matApply M (matApply N x) := by
  ext i
  simp only [matApply_apply_coord, ofMat, toMat, Matrix.mul_apply, Matrix.of_apply]
  change ∑ j : Fin 3, (∑ k : Fin 3, M (i, k) * N (k, j)) * x j =
    ∑ k : Fin 3, M (i, k) * ∑ j : Fin 3, N (k, j) * x j
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma matDet_matOne : matDet matOne = 1 := by simp [matDet, toMat_matOne]

lemma matDet_smul (c : ℝ) (M : Mat3) : matDet (c • M) = c ^ 3 * matDet M := by
  simp [matDet, toMat_smul, Fintype.card_fin]

lemma matDet_mul (M N : Mat3) :
    matDet (ofMat (toMat M * toMat N)) = matDet M * matDet N := by
  simp [matDet, Matrix.det_mul]

lemma continuous_matDet : Continuous matDet := by
  have heq : matDet = fun M =>
      toMat M 0 0 * toMat M 1 1 * toMat M 2 2 -
      toMat M 0 0 * toMat M 1 2 * toMat M 2 1 -
      toMat M 0 1 * toMat M 1 0 * toMat M 2 2 +
      toMat M 0 1 * toMat M 1 2 * toMat M 2 0 +
      toMat M 0 2 * toMat M 1 0 * toMat M 2 1 -
      toMat M 0 2 * toMat M 1 1 * toMat M 2 0 := by
    funext M; exact Matrix.det_fin_three (toMat M)
  rw [heq]
  have hcoord : ∀ i j : Fin 3, Continuous (fun M : Mat3 => toMat M i j) := fun i j =>
    (EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous
  fun_prop

lemma continuous_matApply_fst (x : R3) : Continuous (fun M : Mat3 => matApply M x) := by
  have hpi : Continuous (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      ((EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous).mul continuous_const
  have heq : (fun M : Mat3 => matApply M x) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
        (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) := by
    funext M; ext i; exact matApply_apply_coord M x i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

lemma continuous_rankOne : Continuous rankOne := by
  have hpi : Continuous (fun v : R3 => fun p : Fin 3 × Fin 3 => v p.1 * v p.2) :=
    continuous_pi fun p =>
      ((EuclideanSpace.proj p.1 : R3 →L[ℝ] ℝ).continuous).mul
        ((EuclideanSpace.proj p.2 : R3 →L[ℝ] ℝ).continuous)
  exact (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm.continuous.comp hpi

lemma inner_mat3_eq (A B : Mat3) :
    inner ℝ A B = ∑ i : Fin 3, ∑ j : Fin 3, A (i, j) * B (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [mul_comm]

lemma norm_mat3_sq (A : Mat3) :
    ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (A (i, j)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mat3_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq (A (i, j))).symm

lemma norm_matApply_le_frob (M : Mat3) (x : R3) :
    ‖matApply M x‖ ≤ ‖M‖ * ‖x‖ := by
  have hsq : ‖matApply M x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin 3, (x j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    have hy_sq : ‖matApply M x‖ ^ 2 = ∑ i : Fin 3, ((matApply M x) i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
    rw [hy_sq, mul_pow, norm_mat3_sq, hx_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [matApply_apply_coord]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M (i, j)) (fun j => x j)
  nlinarith [norm_nonneg (matApply M x), mul_nonneg (norm_nonneg M) (norm_nonneg x)]

lemma inner_mat3_matOne (A : Mat3) : inner ℝ A matOne = matTrace A := by
  rw [inner_mat3_eq]
  unfold matTrace Matrix.trace Matrix.diag
  exact Finset.sum_congr rfl fun i _ => by simp [matOne, ofMat, toMat, Matrix.one_apply]

lemma inner_mat3_rankOne (A : Mat3) (v : R3) :
    inner ℝ A (rankOne v) = inner ℝ v (matApply A v) := by
  rw [inner_mat3_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matApply_apply_coord]
  change ∑ j : Fin 3, A (i, j) * (v i * v j) = (∑ j : Fin 3, A (i, j) * v j) * v i
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma matTrace_zero : matTrace 0 = 0 := by
  unfold matTrace; rw [toMat_zero, Matrix.trace_zero]

lemma matTrace_matOne : matTrace matOne = 3 := by
  unfold matTrace Matrix.trace Matrix.diag; simp [toMat_matOne]

lemma matTrace_add (A B : Mat3) : matTrace (A + B) = matTrace A + matTrace B := by
  unfold matTrace; rw [toMat_add, Matrix.trace_add]

lemma matTrace_sub (A B : Mat3) : matTrace (A - B) = matTrace A - matTrace B := by
  unfold matTrace; rw [toMat_sub, Matrix.trace_sub]

lemma matTrace_smul (c : ℝ) (A : Mat3) : matTrace (c • A) = c * matTrace A := by
  unfold matTrace; rw [toMat_smul, Matrix.trace_smul, smul_eq_mul]

lemma matTrace_sum {ι : Type*} (s : Finset ι) (f : ι → Mat3) :
    matTrace (∑ a ∈ s, f a) = ∑ a ∈ s, matTrace (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matTrace_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matTrace_add, ih]

lemma matTrace_rankOne (v : R3) : matTrace (rankOne v) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  unfold matTrace Matrix.trace Matrix.diag
  exact Finset.sum_congr rfl fun i _ => by simp [rankOne, toMat, sq]

lemma matDet_one_add_smul_expansion (A : Mat3) :
    ∃ c₂ c₃ : ℝ, ∀ ε : ℝ,
      matDet (matOne + ε • A) = 1 + ε * matTrace A + ε ^ 2 * c₂ + ε ^ 3 * c₃ := by
  let a := toMat A
  refine ⟨a 0 0 * a 1 1 + a 0 0 * a 2 2 + a 1 1 * a 2 2 -
            a 0 1 * a 1 0 - a 0 2 * a 2 0 - a 1 2 * a 2 1,
          a 0 0 * a 1 1 * a 2 2 - a 0 0 * a 1 2 * a 2 1 -
            a 0 1 * a 1 0 * a 2 2 + a 0 1 * a 1 2 * a 2 0 +
            a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0, fun ε => ?_⟩
  unfold matDet matTrace Matrix.trace Matrix.diag
  rw [Matrix.det_fin_three, toMat_add, toMat_matOne, toMat_smul, Fin.sum_univ_three]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, a]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

def matEquiv (M : Mat3) (hdet : matDet M ≠ 0) : R3 ≃L[ℝ] R3 :=
  let hunit : IsUnit (toMat M).det := isUnit_iff_ne_zero.mpr hdet
  let e : R3 ≃ₗ[ℝ] R3 :=
    { toFun := matApply M
      map_add' := map_add (matApply M)
      map_smul' := map_smul (matApply M)
      invFun := matApply (ofMat (toMat M)⁻¹)
      left_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat, Matrix.nonsing_inv_mul _ hunit, ← matOne, matApply_matOne]
      right_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat,
          Matrix.mul_nonsing_inv _ hunit, ← matOne, matApply_matOne] }
  e.toContinuousLinearEquiv

@[simp] lemma matEquiv_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    matEquiv M hdet x = matApply M x := rfl

@[simp] lemma matEquiv_symm_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    (matEquiv M hdet).symm x = matApply (ofMat (toMat M)⁻¹) x := rfl

def Sym3Sub : Submodule ℝ Mat3 where
  carrier := {M : Mat3 | ∀ i j : Fin 3, M (i, j) = M (j, i)}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {A B} hA hB i j => by
    change A (i, j) + B (i, j) = A (j, i) + B (j, i)
    rw [hA i j, hB i j]
  smul_mem' := fun c {A} hA i j => by
    change c * A (i, j) = c * A (j, i)
    rw [hA i j]

abbrev Sym3 := ↥Sym3Sub

def symOne : Sym3 :=
  ⟨matOne, fun i j => by
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) j i
    simp [Matrix.one_apply, eq_comm]⟩

def symRankOne (v : R3) : Sym3 :=
  ⟨rankOne v, fun i j => by
    change v i * v j = v j * v i
    ring⟩

lemma continuous_symRankOne : Continuous symRankOne :=
  continuous_rankOne.subtype_mk _

def symTraceLin : Sym3 →ₗ[ℝ] ℝ where
  toFun A := matTrace A.1
  map_add' A B := matTrace_add A.1 B.1
  map_smul' c A := by simp [matTrace_smul]

lemma inner_sym3_eq_trace_mul (A B : Sym3) :
    inner ℝ A B = (toMat A.1 * toMat B.1).trace := by
  change inner ℝ A.1 B.1 = (toMat A.1 * toMat B.1).trace
  rw [inner_mat3_eq]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change A.1 (i, j) * B.1 (i, j) = A.1 (i, j) * B.1 (j, i)
  rw [B.2 i j]

lemma norm_sym3_eq_sqrt_trace_sq (A : Sym3) :
    ‖A‖ = Real.sqrt ((toMat A.1 * toMat A.1).trace) := by
  rw [← Real.sqrt_sq (norm_nonneg A), ← real_inner_self_eq_norm_sq, inner_sym3_eq_trace_mul]

lemma inner_sym3_symOne (A : Sym3) : inner ℝ A symOne = symTraceLin A :=
  inner_mat3_matOne A.1

lemma inner_sym3_symRankOne (A : Sym3) (v : R3) :
    inner ℝ A (symRankOne v) = inner ℝ v (matApply A.1 v) :=
  inner_mat3_rankOne A.1 v

lemma symTrace_symOne : symTraceLin symOne = 3 := matTrace_matOne

lemma symTrace_symRankOne (v : R3) : symTraceLin (symRankOne v) = ‖v‖ ^ 2 :=
  matTrace_rankOne v

lemma norm_matApply_sym3_le (H : Sym3) {u : R3} (hu : ‖u‖ = 1) :
    ‖matApply H.1 u‖ ≤ ‖H‖ := by
  calc ‖matApply H.1 u‖ ≤ ‖H.1‖ * ‖u‖ := norm_matApply_le_frob H.1 u
    _ = ‖H‖ := by rw [hu, mul_one]; rfl

def sym3EquivFin6 : Sym3 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun A := ![A.1 (0, 0), A.1 (1, 1), A.1 (2, 2), A.1 (0, 1), A.1 (0, 2), A.1 (1, 2)]
  map_add' A B := by
    ext k; fin_cases k <;> rfl
  map_smul' c A := by
    ext k; fin_cases k <;> rfl
  invFun y :=
    ⟨ofMat ![![y 0, y 3, y 4], ![y 3, y 1, y 5], ![y 4, y 5, y 2]], by
      intro i j
      fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv A := by
    apply Subtype.ext
    ext ⟨i, j⟩
    have hsym := A.2
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact (hsym 1 0).symm
    · rfl
    · rfl
    · exact (hsym 2 0).symm
    · exact (hsym 2 1).symm
    · rfl
  right_inv y := by
    ext k; fin_cases k <;> rfl

lemma finrank_sym3 : Module.finrank ℝ Sym3 = 6 := by
  rw [LinearEquiv.finrank_eq sym3EquivFin6, Module.finrank_fin_fun]

lemma finrank_ker_symTraceLin : Module.finrank ℝ (LinearMap.ker symTraceLin) = 5 := by
  have hrel := LinearMap.finrank_range_add_finrank_ker symTraceLin
  have hrange : LinearMap.range symTraceLin = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / 3) • symOne, ?_⟩
    rw [map_smul, symTrace_symOne, smul_eq_mul]
    ring
  rw [hrange, finrank_top, Module.finrank_self, finrank_sym3] at hrel
  omega

lemma caratheodory_sym3_trace_one {s : Set Sym3} (htr : ∀ X ∈ s, symTraceLin X = 1)
    {Y : Sym3} (hY : Y ∈ convexHull ℝ s) :
    ∃ (r : ℕ) (z : Fin r → Sym3) (α : Fin r → ℝ),
      r ≤ 6 ∧
      Function.Injective z ∧
      (∀ i : Fin r, z i ∈ s) ∧
      (∀ i : Fin r, 0 < α i) ∧
      (∑ i : Fin r, α i = 1) ∧
      (∑ i : Fin r, α i • z i = Y) := by
  obtain ⟨ι, hfin, z₀, α₀, hz₀_range, hz₀_ind, hα₀_pos, hα₀_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hY
  have hvspan : vectorSpan ℝ (Set.range z₀) ≤ LinearMap.ker symTraceLin := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, ⟨i, rfl⟩, y, ⟨j, rfl⟩, rfl⟩
    change symTraceLin (z₀ i - z₀ j) = 0
    rw [map_sub, htr _ (hz₀_range ⟨i, rfl⟩), htr _ (hz₀_range ⟨j, rfl⟩), sub_self]
  have hcard : Fintype.card ι ≤ 6 := by
    calc Fintype.card ι
        ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z₀)) + 1 :=
          AffineIndependent.card_le_finrank_succ hz₀_ind
      _ ≤ Module.finrank ℝ (LinearMap.ker symTraceLin) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_mono hvspan) 1
      _ = 6 := by rw [finrank_ker_symTraceLin]
  let r : ℕ := Fintype.card ι
  let e : Fin r ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨r, fun i => z₀ (e i), fun i => α₀ (e i), hcard, hz₀_ind.injective.comp e.injective,
    fun i => hz₀_range ⟨e i, rfl⟩,
    fun i => hα₀_pos (e i),
    by rw [Equiv.sum_comp e α₀, hα₀_sum],
    by rw [Equiv.sum_comp e (fun i => α₀ i • z₀ i), hcomb]⟩

def cross3 (u v : R3) : R3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

@[simp] lemma cross3_zero (u v : R3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma cross3_one (u v : R3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] lemma cross3_two (u v : R3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma norm_cross3_sq (u v : R3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  have hnorm : ∀ w : R3, ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := fun w => by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm, hnorm, hnorm, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [cross3_zero, cross3_one, cross3_two, RCLike.inner_apply, conj_trivial]
  ring

def rowVec (T : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => T i j)

@[simp] lemma rowVec_apply (T : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    rowVec T i j = T i j := rfl

lemma matApply_coord_eq_inner_rowVec (M : Mat3) (x : R3) (i : Fin 3) :
    (matApply M x) i = inner ℝ (rowVec (toMat M) i) x := by
  rw [matApply_apply_coord, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [toMat, mul_comm]

lemma det_eq_inner_row0_cross (T : Matrix (Fin 3) (Fin 3) ℝ) :
    T.det = inner ℝ (rowVec T 0) (cross3 (rowVec T 1) (rowVec T 2)) := by
  rw [Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [rowVec_apply, cross3_zero, cross3_one, cross3_two, RCLike.inner_apply, conj_trivial]
  ring

lemma det_eq_inner_row1_cross (T : Matrix (Fin 3) (Fin 3) ℝ) :
    T.det = inner ℝ (rowVec T 1) (cross3 (rowVec T 2) (rowVec T 0)) := by
  rw [Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [rowVec_apply, cross3_zero, cross3_one, cross3_two, RCLike.inner_apply, conj_trivial]
  ring

lemma det_eq_inner_row2_cross (T : Matrix (Fin 3) (Fin 3) ℝ) :
    T.det = inner ℝ (rowVec T 2) (cross3 (rowVec T 0) (rowVec T 1)) := by
  rw [Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [rowVec_apply, cross3_zero, cross3_one, cross3_two, RCLike.inner_apply, conj_trivial]
  ring

end

end Hadwiger3D

end

/- Background · ELR · ConvexHelpers -/
section

open Set Metric Topology
open scoped Pointwise

namespace Hadwiger3D

lemma finrank_perp_eq_two (w : S2) : Module.finrank ℝ (Perp w.1) = 2 := by
  have hw_ne : w.1 ≠ 0 := by
    intro h0
    have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at h1; norm_num at h1
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 :=
    finrank_span_singleton hw_ne
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
  have hr3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3))ᗮ = 2
  omega

end Hadwiger3D

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

def IsBody (K : Set R3) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

lemma IsBody.isCompact {K : Set R3} (hK : IsBody K) : IsCompact K := hK.1

lemma IsBody.convex {K : Set R3} (hK : IsBody K) : Convex ℝ K := hK.2.1

lemma IsBody.interior_nonempty {K : Set R3} (hK : IsBody K) : (interior K).Nonempty := hK.2.2

lemma IsBody.translate {K : Set R3} (hK : IsBody K) (b : R3) :
    IsBody ((fun x => x + b) '' K) := by
  let f : R3 ≃ₜ R3 := Homeomorph.addRight b
  have hf : (fun x => x + b) = f := rfl
  refine ⟨hK.isCompact.image f.continuous, ?_, ?_⟩
  · simpa [Set.image_id, add_comm] using hK.convex.translate b
  · rw [hf, ← f.image_interior]
    exact hK.interior_nonempty.image f

lemma IsBody.linear_image {K : Set R3} (hK : IsBody K) (A : R3 ≃L[ℝ] R3) :
    IsBody (A '' K) := by
  refine ⟨hK.isCompact.image A.continuous, hK.convex.linear_image A.toLinearMap, ?_⟩
  change (interior (A.toHomeomorph '' K)).Nonempty
  rw [← A.toHomeomorph.image_interior]
  exact hK.interior_nonempty.image A.toHomeomorph

def suppFn (C : Set R3) (u : R3) : ℝ :=
  sSup ((fun x : R3 => inner ℝ x u) '' C)

lemma inner_le_suppFn {C : Set R3} (hC : IsCompact C) {x : R3} (hx : x ∈ C) (u : R3) :
    inner ℝ x u ≤ suppFn C u :=
  le_csSup ((hC.image (continuous_id.inner continuous_const)).bddAbove) (mem_image_of_mem _ hx)

def SegFree (K : Set R3) (ξ : R3) : Prop :=
  ∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b →
    segment ℝ a b ⊆ frontier K → ¬ ∃ t : ℝ, b - a = t • ξ

def segFreeSet (K : Set R3) : Set S2 :=
  {ξ : S2 | SegFree K ξ.1}

section NormedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma convex_interior_segment_mem {C : Set E} (hconv : Convex ℝ C)
    {p x : E} (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp ⊢
  rcases hp with ⟨r, hr, hball⟩
  refine ⟨t * r, mul_pos ht0 hr, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let z : E := p + t⁻¹ • (y - ((1 - t) • x + t • p))
  have hz_ball : z ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - p = t⁻¹ • (y - ((1 - t) • x + t • p)) := by simp [z]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    calc
      t⁻¹ * ‖y - ((1 - t) • x + t • p)‖ < t⁻¹ * (t * r) :=
        mul_lt_mul_of_pos_left hy (inv_pos.mpr ht0)
      _ = r := by field_simp
  have hzC : z ∈ C := hball hz_ball
  have hy_eq : y = (1 - t) • x + t • z := by
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hy_eq]
  exact hconv hx hzC (sub_nonneg.mpr ht1) ht0.le (by ring)

lemma closure_interior_eq_of_convex {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hne : (interior C).Nonempty) : closure (interior C) = C := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset hclosed
  · intro x hx
    rcases hne with ⟨p, hp⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * ‖p - x‖ < ε := by
      refine ⟨min 1 (ε / (2 * (‖p - x‖ + 1))), ?_, min_le_left _ _, ?_⟩
      · exact lt_min zero_lt_one (div_pos hε (by positivity))
      · have hle : min 1 (ε / (2 * (‖p - x‖ + 1))) ≤ ε / (2 * (‖p - x‖ + 1)) := min_le_right _ _
        have hpos : (0 : ℝ) < 2 * (‖p - x‖ + 1) := by positivity
        calc
          min 1 (ε / (2 * (‖p - x‖ + 1))) * ‖p - x‖
              ≤ (ε / (2 * (‖p - x‖ + 1))) * ‖p - x‖ :=
                mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ < (ε / (2 * (‖p - x‖ + 1))) * (2 * (‖p - x‖ + 1)) := by
                apply mul_lt_mul_of_pos_left _ (div_pos hε hpos)
                linarith [norm_nonneg (p - x)]
          _ = ε := by field_simp
    refine ⟨(1 - t) • x + t • p, convex_interior_segment_mem hconv hp hx ht0 ht1, ?_⟩
    rw [dist_eq_norm]
    have hdiff : x - ((1 - t) • x + t • p) = (-t) • (p - x) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    exact htε

lemma frontier_eq_diff_interior_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hclosed : IsClosed C) : frontier C = C \ interior C := by
  rw [frontier, hclosed.closure_eq]

omit [NormedSpace ℝ E] in
lemma exists_closedBall_subset_of_zero_mem_interior {C : Set E} (h0 : (0 : E) ∈ interior C) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E) r ⊆ C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  rcases h0 with ⟨r, hr, hball⟩
  refine ⟨r / 2, half_pos hr, Subset.trans ?_ hball⟩
  exact Metric.closedBall_subset_ball (half_lt_self hr)

end NormedHelpers

section R3Helpers

lemma exists_supporting_normal_of_frontier {K : Set R3} (hK : IsBody K)
    {x₀ : R3} (hx₀ : x₀ ∈ frontier K) :
    ∃ n : S2, ∀ x ∈ K, inner ℝ n.1 x ≤ inner ℝ n.1 x₀ := by
  have hcomp := hK.isCompact
  have hconv := hK.convex
  have hne := hK.interior_nonempty
  have hx₀_not_int : x₀ ∉ interior K := by
    rw [frontier_eq_diff_interior_of_isClosed hcomp.isClosed] at hx₀
    exact hx₀.2
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hx₀_not_int
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hv_apply : ∀ y : R3, f y = inner ℝ v y := by
    intro y; rw [← (InnerProductSpace.toDual ℝ R3).apply_symm_apply f]; rfl
  have hv_ne : v ≠ 0 := by
    intro hv0
    rcases hne with ⟨p, hp⟩
    have hlt := hsep p hp
    rw [hv_apply, hv_apply, hv0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl _ hlt
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let n : R3 := ‖v‖⁻¹ • v
  have hn_norm : ‖n‖ = 1 := by simp [n, norm_smul, inv_mul_cancel₀ hnv.ne']
  refine ⟨⟨n, by simpa [Metric.mem_sphere, dist_zero_right] using hn_norm⟩, ?_⟩
  have hle_int : ∀ y ∈ interior K, inner ℝ n y ≤ inner ℝ n x₀ := by
    intro y hy
    have hlt := hsep y hy
    rw [hv_apply, hv_apply] at hlt
    simp only [n, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hnv.le)
  have hclosed_le : IsClosed {y : R3 | inner ℝ n y ≤ inner ℝ n x₀} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  intro x hx
  have hx_cl : x ∈ closure (interior K) := by
    rwa [closure_interior_eq_of_convex hcomp.isClosed hconv hne]
  exact closure_minimal (s := interior K) (fun y hy => hle_int y hy) hclosed_le hx_cl

lemma suppFn_eq_of_max {K : Set R3} {n x₀ : R3} (hx₀ : x₀ ∈ K)
    (hmax : ∀ x ∈ K, inner ℝ n x ≤ inner ℝ n x₀) :
    suppFn K n = inner ℝ n x₀ := by
  unfold suppFn
  apply le_antisymm
  · refine csSup_le ⟨inner ℝ x₀ n, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [real_inner_comm n x]; exact hmax x hx
  · refine le_csSup ?_ ⟨x₀, hx₀, real_inner_comm n x₀⟩
    refine ⟨inner ℝ n x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [real_inner_comm n x]; exact hmax x hx

lemma suppFn_pos_of_zero_mem_interior {K : Set R3} (hcomp : IsCompact K)
    (h0 : (0 : R3) ∈ interior K) {n : R3} (hn : n ≠ 0) :
    0 < suppFn K n := by
  rcases exists_closedBall_subset_of_zero_mem_interior h0 with ⟨r, hr, hball⟩
  let x : R3 := (r / ‖n‖) • n
  have hxK : x ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (norm_pos_iff.mpr hn))]
    have hnn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    field_simp; exact le_rfl
  have hle : inner ℝ x n ≤ suppFn K n := inner_le_suppFn hcomp hxK n
  have hval : inner ℝ x n = r * ‖n‖ := by
    simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    field_simp
  have hpos : 0 < r * ‖n‖ := mul_pos hr (norm_pos_iff.mpr hn)
  linarith

lemma inner_le_suppFn_left {K : Set R3} (hcomp : IsCompact K) (n : R3) {x : R3} (hx : x ∈ K) :
    inner ℝ n x ≤ suppFn K n := by
  rw [real_inner_comm]
  exact inner_le_suppFn hcomp hx n

end R3Helpers

end

end Hadwiger3D.SegmentFreeAux

end

/- Background · ELR · MeasureZero -/
section

open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D

open SegmentFreeAux

noncomputable section

section LipschitzSphereMeasureZero

private def negS2 (u : S2) : S2 :=
  ⟨-u.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp u.2)⟩

private lemma mem_subinterval_of_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) (N : ℕ) :
    ∃ k : Fin (N + 1),
      a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1)) ≤ t ∧
      t ≤ a + ((k : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let h : ℝ := (b - a) / ((N : ℝ) + 1)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hNpos
  by_cases htb : t = b
  · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_, ?_⟩
    · have h1 : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
      nlinarith
    · have h1 : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
      linarith
  · have hlt : t < b := lt_of_le_of_ne ht.2 htb
    let x : ℝ := (t - a) / h
    have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht.1) hh.le
    have hxN : x < (N : ℝ) + 1 := by
      rw [div_lt_iff₀ hh]
      have h1 : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
      linarith
    let n : ℕ := ⌊x⌋₊
    have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx0
    have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn_lt : n < N + 1 := by
      have : (n : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.cast_lt.mp this
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · have := (le_div_iff₀ hh).mp hn_le; linarith
    · have := (div_lt_iff₀ hh).mp hx_lt; linarith

theorem lipschitz_sphere_measure_zero_of_cap
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    ∃ B : Set S2, MeasurableSet B ∧
      {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} ⊆ B ∧ σSphere B = 0 := by
  classical
  let h : ℕ → ℝ := fun N => (b - a) / ((N : ℝ) + 1)
  let J : (N : ℕ) → Fin (N + 1) → Set ℝ := fun N k =>
    Set.Icc (a + (k : ℝ) * h N) (a + ((k : ℝ) + 1) * h N)
  let δ : ℕ → ℝ := fun N => L * h N
  let cap : S2 → ℝ → Set S2 := fun u₀ r => {u : S2 | dist u.1 u₀.1 ≤ r}
  have hcap_meas : ∀ u₀ r, MeasurableSet (cap u₀ r) := fun u₀ r =>
    (isClosed_le ((continuous_subtype_val).dist continuous_const) continuous_const).measurableSet
  let piece : (N : ℕ) → Fin (N + 1) → Set S2 := fun N k =>
    if hne : (T ∩ J N k).Nonempty then
      cap (F hne.some) (δ N) ∪ cap (negS2 (F hne.some)) (δ N)
    else ∅
  let E : ℕ → Set S2 := fun N => ⋃ k : Fin (N + 1), piece N k
  let B : Set S2 := ⋂ N : ℕ, E N
  have hE_meas : ∀ N, MeasurableSet (E N) := fun N => by
    refine MeasurableSet.iUnion (fun k => ?_)
    dsimp only [piece]
    split_ifs
    · exact (hcap_meas _ _).union (hcap_meas _ _)
    · exact MeasurableSet.empty
  have hB_meas : MeasurableSet B := MeasurableSet.iInter hE_meas
  have hsub : {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} ⊆ B := by
    rintro u ⟨t, htT, hu⟩
    rw [mem_iInter]
    intro N
    obtain ⟨k, hk1, hk2⟩ := mem_subinterval_of_mem_Icc hab (hT htT) N
    have htk : t ∈ T ∩ J N k := ⟨htT, hk1, hk2⟩
    have hne : (T ∩ J N k).Nonempty := ⟨t, htk⟩
    rw [mem_iUnion]
    refine ⟨k, ?_⟩
    dsimp only [piece]
    rw [dite_eq_left hne]
    have ht0T : hne.some ∈ T := hne.some_mem.1
    have ht0J : hne.some ∈ J N k := hne.some_mem.2
    have htdist : |t - hne.some| ≤ h N := by
      rw [abs_le]; constructor <;> linarith [ht0J.1, ht0J.2]
    have hFdist : dist (F t).1 (F hne.some).1 ≤ δ N := by
      calc
        dist (F t).1 (F hne.some).1 ≤ L * |t - hne.some| := hLip t htT hne.some ht0T
        _ ≤ L * h N := mul_le_mul_of_nonneg_left htdist hL
    rcases hu with rfl | hneg
    · left; exact hFdist
    · right
      change dist u.1 (-(F hne.some).1) ≤ δ N
      rw [hneg, dist_neg_neg]; exact hFdist
  have hB_zero : σSphere B = 0 := by
    have hle_bound : ∀ N : ℕ, δ N ≤ 2 →
        σSphere B ≤ ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))) := by
      intro N hδ2
      have hδ0 : 0 ≤ δ N := mul_nonneg hL (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))
      have hB_le : σSphere B ≤ σSphere (E N) := measure_mono (iInter_subset E N)
      have hE_le : σSphere (E N) ≤ ∑ k : Fin (N + 1), σSphere (piece N k) :=
        measure_iUnion_fintype_le σSphere (piece N)
      have hpiece_le : ∀ k : Fin (N + 1),
          σSphere (piece N k) ≤ ENNReal.ofReal ((δ N) ^ 2
            / 4) + ENNReal.ofReal ((δ N) ^ 2 / 4) := by
        intro k; dsimp only [piece]; split_ifs with hne
        · exact (measure_union_le _ _).trans
            (add_le_add (hcap (F hne.some) (δ N) hδ0 hδ2)
              (hcap (negS2 (F hne.some)) (δ N) hδ0 hδ2))
        · simp
      have hsum_le : ∑ k : Fin (N + 1), σSphere (piece N k) ≤
          ∑ _k : Fin (N + 1), (ENNReal.ofReal ((δ N) ^ 2 / 4) + ENNReal.ofReal ((δ N) ^ 2 / 4)) :=
        Finset.sum_le_sum (fun k _ => hpiece_le k)
      have hcalc : ∑ _k : Fin (N + 1),
          (ENNReal.ofReal ((δ N) ^ 2 / 4) + ENNReal.ofReal ((δ N) ^ 2 / 4)) =
          ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_natCast (N + 1),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; push_cast
        have hNne : ((N : ℝ) + 1) ≠ 0 := by positivity
        dsimp only [δ, h]; field_simp; ring
      exact hB_le.trans (hE_le.trans (hsum_le.trans hcalc.le))
    have htend : Filter.Tendsto
        (fun N : ℕ => ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))))
        Filter.atTop (𝓝 0) := by
      have hreal : Filter.Tendsto
          (fun N : ℕ => L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1)))
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := h1.const_mul (L ^ 2 * (b - a) ^ 2 / 2)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      rwa [ENNReal.ofReal_zero] at hcomp
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        σSphere B ≤ ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L * (b - a) / 2)
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      apply hle_bound N
      dsimp only [δ, h]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend hev)
  exact ⟨B, hB_meas, hsub, hB_zero⟩

theorem lipschitz_sphere_outer_measure_zero_of_cap
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    σSphere {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} = 0 := by
  rcases lipschitz_sphere_measure_zero_of_cap hcap hab hL hT hLip with ⟨B, _, hsub, hB0⟩
  exact measure_mono_null hsub hB0

end LipschitzSphereMeasureZero

section FlatFacesMeasureZero

def SegmentFreeAux.exposedFace (K : Set R3) (n : R3) : Set R3 :=
  {x ∈ K | inner ℝ n x = suppFn K n}

def flatFaceNormals (K : Set R3) : Set S2 :=
  {n : S2 | ∃ x₀ x₁ x₂ : R3,
    x₀ ∈ exposedFace K n.1 ∧ x₁ ∈ exposedFace K n.1 ∧ x₂ ∈ exposedFace K n.1 ∧
    AffineIndependent ℝ ![x₀, x₁, x₂]}

def flatFaceGreatCircles (K : Set R3) : Set S2 :=
  ⋃ n ∈ flatFaceNormals K, {u : S2 | inner ℝ n.1 u.1 = 0}

lemma SegmentFreeAux.exposedFace_subset_frontier {K : Set R3} (hcomp : IsCompact K) {n : R3}
    (hn : n ≠ 0) :
    exposedFace K n ⊆ frontier K := by
  rintro x ⟨hxK, hxval⟩
  rw [frontier_eq_diff_interior_of_isClosed hcomp.isClosed]
  refine ⟨hxK, fun hx_int => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
  rcases hx_int with ⟨r, hr, hball⟩
  have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn
  let y : R3 := x + (r / (2 * ‖n‖)) • n
  have hyK : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = (r / (2 * ‖n‖)) • n := by simp [y]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity))]
    field_simp; linarith
  have hle := inner_le_suppFn_left hcomp n hyK
  have hval : inner ℝ n y = suppFn K n + r * ‖n‖ / 2 := by
    simp only [y, inner_add_right, real_inner_smul_right, hxval, real_inner_self_eq_norm_sq]
    have hne : ‖n‖ ≠ 0 := hnn.ne'
    field_simp
  have hpos : 0 < r * ‖n‖ / 2 := by positivity
  linarith

private lemma exists_relBall_in_exposedFace {K : Set R3} (hK : IsBody K)
    {n : S2} (hn : n ∈ flatFaceNormals K) :
    ∃ (x_c : R3) (δ : ℝ), 0 < δ ∧ x_c ∈ exposedFace K n.1 ∧
      ∀ v : Perp n.1, ‖v‖ < δ → x_c + (v : R3) ∈ exposedFace K n.1 := by
  rcases hn with ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, haff⟩
  let v₁ : R3 := x₁ - x₀
  let v₂ : R3 := x₂ - x₀
  have hv₁ : v₁ ∈ Perp n.1 := by
    intro a ha; rw [Submodule.mem_span_singleton] at ha; rcases ha with ⟨c, rfl⟩
    simp only [v₁, inner_sub_right, real_inner_smul_left, hx₁.2, hx₀.2, sub_self]
  have hv₂ : v₂ ∈ Perp n.1 := by
    intro a ha; rw [Submodule.mem_span_singleton] at ha; rcases ha with ⟨c, rfl⟩
    simp only [v₂, inner_sub_right, real_inner_smul_left, hx₂.2, hx₀.2, sub_self]
  let wvec : Fin 2 → Perp n.1 := ![⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩]
  have hli : LinearIndependent ℝ wvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_val : g 0 • v₁ + g 1 • v₂ = 0 := by
      have h1 := congrArg Subtype.val hg
      rw [Fin.sum_univ_two] at h1; simpa [wvec] using h1
    let c : Fin 3 → ℝ := ![-(g 0 + g 1), g 0, g 1]
    have hc_sum : ∑ i : Fin 3, c i = 0 := by rw [Fin.sum_univ_three]; simp [c]
    have hc_comb : Finset.univ.weightedVSub ![x₀, x₁, x₂] c = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hc_sum, Fin.sum_univ_three]
      change -(g 0 + g 1) • x₀ + g 0 • x₁ + g 1 • x₂ = 0
      have heq : -(g 0 + g 1) • x₀ + g 0 • x₁ + g 1 • x₂ = g 0 • v₁ + g 1 • v₂ := by
        dsimp only [v₁, v₂]; module
      rw [heq, hg_val]
    have hzero := haff Finset.univ c hc_sum hc_comb
    intro i; fin_cases i
    · simpa [c] using hzero 1 (Finset.mem_univ _)
    · simpa [c] using hzero 2 (Finset.mem_univ _)
  have hfin : Module.finrank ℝ (Perp n.1) = 2 := finrank_perp_eq_two n
  let b : Module.Basis (Fin 2) ℝ (Perp n.1) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
  have hcont : Continuous b.equivFun := b.equivFun.toLinearMap.continuous_of_finiteDimensional
  rcases Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1 / 6) (by norm_num) with
    ⟨δ, hδ, hball⟩
  let x_c : R3 := (1 / 3 : ℝ) • x₀ + (1 / 3 : ℝ) • x₁ + (1 / 3 : ℝ) • x₂
  have hcomb3 : ∀ (a b' c' : ℝ), 0 < a → 0 < b' → 0 < c' → a + b' + c' = 1 →
      a • x₀ + b' • x₁ + c' • x₂ ∈ exposedFace K n.1 := by
    intro a b' c' ha hb' hc' hsum
    have hbc : 0 < b' + c' := add_pos hb' hc'
    have hmid : (b' / (b' + c')) • x₁ + (c' / (b' + c')) • x₂ ∈ K :=
      hK.convex hx₁.1 hx₂.1 (div_nonneg hb'.le hbc.le) (div_nonneg hc'.le hbc.le) (by field_simp)
    have hpt : a • x₀ + (b' + c') • ((b' / (b' + c')) • x₁ + (c' / (b' + c')) • x₂) ∈ K :=
      hK.convex hx₀.1 hmid ha.le hbc.le (by linarith)
    have heq : a • x₀ + (b' + c') • ((b' / (b' + c')) • x₁ + (c' / (b' + c')) • x₂) =
        a • x₀ + b' • x₁ + c' • x₂ := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc.ne', mul_div_cancel₀ _ hbc.ne',
        add_assoc]
    rw [heq] at hpt
    refine ⟨hpt, ?_⟩
    simp only [inner_add_right, real_inner_smul_right, hx₀.2, hx₁.2, hx₂.2]
    have : a * suppFn K n.1 + b' * suppFn K n.1 + c' * suppFn K n.1 =
        (a + b' + c') * suppFn K n.1 := by ring
    rw [this, hsum, one_mul]
  have hxc : x_c ∈ exposedFace K n.1 := hcomb3 (1/3) (1/3) (1/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨x_c, δ, hδ, hxc, ?_⟩
  intro v hv
  have hdist : dist (b.equivFun v) (b.equivFun 0) < 1 / 6 :=
    hball (by simpa [dist_zero_right] using hv)
  rw [map_zero, dist_zero_right] at hdist
  let α₁ : ℝ := b.equivFun v 0
  let α₂ : ℝ := b.equivFun v 1
  have hα₁ : |α₁| < 1 / 6 := lt_of_le_of_lt (norm_le_pi_norm (b.equivFun v) 0) hdist
  have hα₂ : |α₂| < 1 / 6 := lt_of_le_of_lt (norm_le_pi_norm (b.equivFun v) 1) hdist
  rw [abs_lt] at hα₁ hα₂
  have hv_repr : (v : R3) = α₁ • v₁ + α₂ • v₂ := by
    have hsum := (b.sum_repr v).symm
    rw [Fin.sum_univ_two] at hsum
    have hval := congrArg Subtype.val hsum
    simpa [b, wvec, α₁, α₂] using hval
  have heq : x_c + (v : R3) =
      (1 / 3 - α₁ - α₂) • x₀ + (1 / 3 + α₁) • x₁ + (1 / 3 + α₂) • x₂ := by
    rw [hv_repr]; dsimp only [x_c, v₁, v₂]; module
  rw [heq]
  exact hcomb3 _ _ _ (by linarith) (by linarith) (by linarith) (by ring)

theorem flatFaceNormals_countable {K : Set R3} (hK : IsBody K) (h0 : (0 : R3) ∈ interior K) :
    (flatFaceNormals K).Countable := by
  have hcone_data : ∀ n : flatFaceNormals K,
      ∃ (C : Set R3), IsOpen C ∧ C.Nonempty ∧
        ∀ z ∈ C, ∃ (τ : ℝ) (δ' : ℝ), 0 < τ ∧ 0 < δ' ∧
          τ • z ∈ exposedFace K n.1.1 ∧
          ∀ v : Perp n.1.1, ‖v‖ < δ' → τ • z + (v : R3) ∈ K := by
    rintro ⟨n, hn⟩
    obtain ⟨x_c, δ, hδ, hxc, hrel⟩ := exists_relBall_in_exposedFace hK hn
    have hn_ne : n.1 ≠ 0 := by
      intro h0eq; have h1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
      rw [h0eq, norm_zero] at h1; norm_num at h1
    let β : ℝ := suppFn K n.1
    have hβ : 0 < β := suppFn_pos_of_zero_mem_interior hK.isCompact h0 hn_ne
    let U : Set R3 := {z : R3 | 0 < inner ℝ n.1 z}
    let C : Set R3 := {z : R3 | 0 < inner ℝ n.1 z ∧ ‖(β / inner ℝ n.1 z) • z - x_c‖ < δ}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hmap_cont : ContinuousOn (fun z : R3 => ‖(β / inner ℝ n.1 z) • z - x_c‖) U := by
      have hdiv : ContinuousOn (fun z : R3 => β / inner ℝ n.1 z) U :=
        ContinuousOn.div continuousOn_const (continuous_const.inner continuous_id).continuousOn
          (fun _ hz => ne_of_gt hz)
      exact ((hdiv.smul continuousOn_id).sub continuousOn_const).norm
    have hC_open : IsOpen C := by
      have heq : C = U ∩ (fun z : R3 => ‖(β / inner ℝ n.1 z) • z - x_c‖) ⁻¹' Set.Iio δ := by
        ext z; simp [C, U]
      rw [heq]; exact hmap_cont.isOpen_inter_preimage hU_open isOpen_Iio
    have hC_ne : C.Nonempty := ⟨x_c, by simpa [β, hxc.2] using hβ,
      by simp [β, hxc.2, div_self hβ.ne', hδ]⟩
    refine ⟨C, hC_open, hC_ne, ?_⟩
    rintro z ⟨hzpos, hzdist⟩
    let τ : ℝ := β / inner ℝ n.1 z
    have hτ : 0 < τ := div_pos hβ hzpos
    have hdiff_perp : τ • z - x_c ∈ Perp n.1 := by
      intro a ha; rw [Submodule.mem_span_singleton] at ha; rcases ha with ⟨c, rfl⟩
      simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxc.2, τ, β]
      have hz_ne : inner ℝ n.1 z ≠ 0 := hzpos.ne'
      field_simp; ring
    let d : Perp n.1 := ⟨τ • z - x_c, hdiff_perp⟩
    have hd_norm : ‖d‖ < δ := hzdist
    have htz_face : τ • z ∈ exposedFace K n.1 := by simpa [d] using hrel d hd_norm
    refine ⟨τ, δ - ‖d‖, hτ, sub_pos.mpr hd_norm, htz_face, ?_⟩
    intro v hv
    have hdv : ‖d + v‖ < δ := lt_of_le_of_lt (norm_add_le d v) (by linarith)
    have hmem := (hrel (d + v) hdv).1
    have heq : x_c + ((d + v : Perp n.1) : R3) = τ • z + (v : R3) := by
      change x_c + ((τ • z - x_c) + (v : R3)) = τ • z + (v : R3); abel
    rwa [heq] at hmem
  choose cone hcone_open hcone_ne hcone_prop using hcone_data
  have hdisj : Pairwise (fun n₁ n₂ : flatFaceNormals K => Disjoint (cone n₁) (cone n₂)) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨τ₁, δ₁, hτ₁, hδ₁, hface₁, hball₁⟩ := hcone_prop n₁ z hz₁
    obtain ⟨τ₂, _, hτ₂, _, hface₂, _⟩ := hcone_prop n₂ z hz₂
    have hn₁_ne : n₁.1.1 ≠ 0 := by
      intro h0eq; have h1 : ‖n₁.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₁.1.2
      rw [h0eq, norm_zero] at h1; norm_num at h1
    have hn₂_ne : n₂.1.1 ≠ 0 := by
      intro h0eq; have h1 : ‖n₂.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₂.1.2
      rw [h0eq, norm_zero] at h1; norm_num at h1
    have hfr₁ : τ₁ • z ∈ frontier K := exposedFace_subset_frontier hK.isCompact hn₁_ne hface₁
    have hfr₂ : τ₂ • z ∈ frontier K := exposedFace_subset_frontier hK.isCompact hn₂_ne hface₂
    have hτ_eq : τ₁ = τ₂ := by
      by_contra hτne
      rcases lt_or_gt_of_ne hτne with hlt | hgt
      · have hcomb : τ₁ • z = (1 - (1 - τ₁ / τ₂)) • (τ₂ • z) + (1 - τ₁ / τ₂) • (0 : R3) := by
          simp only [sub_sub_cancel, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hτ₂.ne']
        have hint : τ₁ • z ∈ interior K := by
          rw [hcomb]
          exact convex_interior_segment_mem hK.convex h0 hface₂.1
            (sub_pos.mpr ((div_lt_one hτ₂).mpr hlt)) (by linarith [div_pos hτ₁ hτ₂])
        exact hfr₁.2 hint
      · have hcomb : τ₂ • z = (1 - (1 - τ₂ / τ₁)) • (τ₁ • z) + (1 - τ₂ / τ₁) • (0 : R3) := by
          simp only [sub_sub_cancel, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hτ₁.ne']
        have hint : τ₂ • z ∈ interior K := by
          rw [hcomb]
          exact convex_interior_segment_mem hK.convex h0 hface₁.1
            (sub_pos.mpr ((div_lt_one hτ₁).mpr hgt)) (by linarith [div_pos hτ₂ hτ₁])
        exact hfr₂.2 hint
    let xstar : R3 := τ₁ • z
    have hx₂ : xstar ∈ exposedFace K n₂.1.1 := by simpa [xstar, hτ_eq] using hface₂
    have horth : ∀ v : Perp n₁.1.1, inner ℝ n₂.1.1 (v : R3) = 0 := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let t : ℝ := δ₁ / (2 * ‖v‖)
        have ht : 0 < t := div_pos hδ₁ (by positivity)
        have htv_norm : ‖t • v‖ < δ₁ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; dsimp only [t]
          have : ‖v‖ ≠ 0 := hnv.ne'
          field_simp; linarith
        have hp_mem : xstar + (t • v : Perp n₁.1.1) ∈ K := hball₁ (t • v) htv_norm
        have hm_mem : xstar + (-(t • v) : Perp n₁.1.1) ∈ K :=
          hball₁ (-(t • v)) (by simpa using htv_norm)
        have hp_le := inner_le_suppFn_left hK.isCompact n₂.1.1 hp_mem
        have hm_le := inner_le_suppFn_left hK.isCompact n₂.1.1 hm_mem
        simp only [Submodule.coe_smul_of_tower, Submodule.coe_neg, inner_add_right,
          inner_neg_right, real_inner_smul_right, hx₂.2] at hp_le hm_le
        have hmul0 : t * inner ℝ n₂.1.1 (v : R3) = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left ht.ne'
    have hn₁_norm : ‖n₁.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₁.1.2
    have hn₂_norm : ‖n₂.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₂.1.2
    let u : R3 := n₂.1.1 - (inner ℝ n₁.1.1 n₂.1.1) • n₁.1.1
    have hu_perp : u ∈ Perp n₁.1.1 := by
      intro a ha; rw [Submodule.mem_span_singleton] at ha; rcases ha with ⟨c, rfl⟩
      simp only [u, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn₁_norm]
      ring
    have hu0 := horth ⟨u, hu_perp⟩
    simp only [u, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn₂_norm, real_inner_comm n₁.1.1 n₂.1.1] at hu0
    have hsq : inner ℝ n₁.1.1 n₂.1.1 = 1 ∨ inner ℝ n₁.1.1 n₂.1.1 = -1 := by
      have : (inner ℝ n₁.1.1 n₂.1.1 - 1) * (inner ℝ n₁.1.1 n₂.1.1 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linarith
      · right; linarith
    rcases hsq with hpos1 | hneg1
    · have hnorm_sub : ‖n₁.1.1 - n₂.1.1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm n₁.1.1 n₂.1.1, hn₁_norm, hn₂_norm, hpos1]
        norm_num
      exact hne (Subtype.ext (Subtype.ext (sub_eq_zero.mp
        (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub)))))
    · have hnorm_add : ‖n₁.1.1 + n₂.1.1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm n₁.1.1 n₂.1.1, hn₁_norm, hn₂_norm, hneg1]
        norm_num
      have hneg_eq : n₁.1.1 = -n₂.1.1 :=
        eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_add))
      have hβ₁ : 0 < suppFn K n₁.1.1 := suppFn_pos_of_zero_mem_interior hK.isCompact h0 hn₁_ne
      have hβ₂ : 0 < suppFn K n₂.1.1 := suppFn_pos_of_zero_mem_interior hK.isCompact h0 hn₂_ne
      have h1 : -suppFn K n₂.1.1 = suppFn K n₁.1.1 := by
        rw [← hface₁.2, hneg_eq, inner_neg_left, hx₂.2]
      linarith
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense R3
  have hpick : ∀ n : flatFaceNormals K, ∃ d ∈ D, d ∈ cone n := fun n => by
    rcases hD_dense.inter_open_nonempty (cone n) (hcone_open n) (hcone_ne n) with ⟨d, hdC, hdD⟩
    exact ⟨d, hdD, hdC⟩
  choose f hfD hfC using hpick
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ heq; by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hfC n₁) (heq ▸ hfC n₂)
  have instCountableD : Countable D := hD_count.to_subtype
  have instCountableNormals : Countable (flatFaceNormals K) :=
    Function.Injective.countable (f := fun n => (⟨f n, hfD n⟩ : D))
      (fun n₁ n₂ h => hf_inj (congrArg Subtype.val h))
  exact Set.to_countable (flatFaceNormals K)

theorem flat_faces_countable_measure_zero_of_gc
    (hgc : ∀ n : R3, n ≠ 0 → σSphere {u : S2 | inner ℝ n u.1 = 0} = 0)
    {K : Set R3} (hK : IsBody K) (h0 : (0 : R3) ∈ interior K) :
    MeasurableSet (flatFaceGreatCircles K) ∧ σSphere (flatFaceGreatCircles K) = 0 := by
  have hcount := flatFaceNormals_countable hK h0
  constructor
  · refine MeasurableSet.biUnion hcount (fun n _ => ?_)
    exact (isClosed_eq
      (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  · refine (measure_biUnion_null_iff hcount).mpr (fun n _ => ?_)
    have hn_ne : n.1 ≠ 0 := by
      intro h0eq; have h1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
      rw [h0eq, norm_zero] at h1; norm_num at h1
    exact hgc n.1 hn_ne

end FlatFacesMeasureZero

end
end Hadwiger3D

end

/- Background · ELR · SliceProfile -/
section

open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

abbrev R2 := EuclideanSpace ℝ (Fin 2)

def embed3 (z : ℝ) (x : R2) : R3 :=
  WithLp.toLp 2 ![x 0, x 1, z]

def proj2 (x : R3) : R2 :=
  WithLp.toLp 2 ![x 0, x 1]

def rot90 (e : R2) : R2 :=
  WithLp.toLp 2 ![-(e 1), e 0]

@[simp] lemma embed3_zero (z : ℝ) (x : R2) : embed3 z x 0 = x 0 := rfl
@[simp] lemma embed3_one (z : ℝ) (x : R2) : embed3 z x 1 = x 1 := rfl
@[simp] lemma embed3_two (z : ℝ) (x : R2) : embed3 z x 2 = z := rfl

@[simp] lemma proj2_zero (x : R3) : proj2 x 0 = x 0 := rfl
@[simp] lemma proj2_one (x : R3) : proj2 x 1 = x 1 := rfl

@[simp] lemma rot90_zero (e : R2) : rot90 e 0 = -(e 1) := rfl
@[simp] lemma rot90_one (e : R2) : rot90 e 1 = e 0 := rfl

lemma embed3_proj2 (x : R3) : embed3 (x 2) (proj2 x) = x := by
  ext i; fin_cases i <;> rfl

lemma proj2_embed3 (z : ℝ) (x : R2) : proj2 (embed3 z x) = x := by
  ext i; fin_cases i <;> rfl

lemma embed3_add (z₁ z₂ : ℝ) (x₁ x₂ : R2) :
    embed3 (z₁ + z₂) (x₁ + x₂) = embed3 z₁ x₁ + embed3 z₂ x₂ := by
  ext i; fin_cases i <;> simp [embed3]

lemma embed3_sub (z₁ z₂ : ℝ) (x₁ x₂ : R2) :
    embed3 (z₁ - z₂) (x₁ - x₂) = embed3 z₁ x₁ - embed3 z₂ x₂ := by
  ext i; fin_cases i <;> simp [embed3]

lemma embed3_smul (a z : ℝ) (x : R2) :
    embed3 (a * z) (a • x) = a • embed3 z x := by
  ext i; fin_cases i <;> simp [embed3]

lemma embed3_affine_comb (q : ℝ) {a b : ℝ} (hab : a + b = 1) (x₁ x₂ : R2) :
    embed3 q (a • x₁ + b • x₂) = a • embed3 q x₁ + b • embed3 q x₂ := by
  have hq : a * q + b * q = q := by
    calc a * q + b * q = (a + b) * q := by ring
      _ = q := by rw [hab, one_mul]
  rw [← embed3_smul, ← embed3_smul, ← embed3_add, hq]

lemma continuous_embed3 (z : ℝ) : Continuous (embed3 z) := by
  have h1 : Continuous (fun x : R2 => (![x 0, x 1, z] : Fin 3 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous
    · exact continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h1

lemma norm_sq_R2 (x : R2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_R3 (x : R3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]

lemma inner_R2 (x y : R2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

lemma norm_rot90 (e : R2) : ‖rot90 e‖ = ‖e‖ := by
  have hsq : ‖rot90 e‖ ^ 2 = ‖e‖ ^ 2 := by rw [norm_sq_R2, norm_sq_R2]; simp; ring
  nlinarith [norm_nonneg (rot90 e), norm_nonneg e]

lemma inner_rot90 (e : R2) : inner ℝ e (rot90 e) = 0 := by
  rw [inner_R2]; simp; ring

lemma decomp_R2 {e : R2} (he : ‖e‖ = 1) (x : R2) :
    x = (inner ℝ x (rot90 e)) • rot90 e + (inner ℝ x e) • e := by
  have hesq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by have := norm_sq_R2 e; rw [he] at this; linarith
  ext i; fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_zero, inner_R2, rot90_one]
    calc x 0 = x 0 * ((e 0) ^ 2 + (e 1) ^ 2) := by rw [hesq, mul_one]
      _ = (x 0 * -(e 1) + x 1 * e 0) * -(e 1) + (x 0 * e 0 + x 1 * e 1) * e 0 := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_zero, inner_R2, rot90_one]
    calc x 1 = x 1 * ((e 0) ^ 2 + (e 1) ^ 2) := by rw [hesq, mul_one]
      _ = (x 0 * -(e 1) + x 1 * e 0) * e 0 + (x 0 * e 0 + x 1 * e 1) * e 1 := by ring

lemma norm_sq_decomp_R2 {e : R2} (he : ‖e‖ = 1) (x : R2) :
    ‖x‖ ^ 2 = (inner ℝ x (rot90 e)) ^ 2 + (inner ℝ x e) ^ 2 := by
  have hesq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by have := norm_sq_R2 e; rw [he] at this; linarith
  rw [norm_sq_R2, inner_R2, inner_R2]; simp; nlinarith

lemma norm_embed3_one_ge_one (v : R2) : 1 ≤ ‖embed3 1 v‖ := by
  have hsq : 1 ≤ ‖embed3 1 v‖ ^ 2 := by
    rw [norm_sq_R3]
    change 1 ≤ v 0 ^ 2 + v 1 ^ 2 + (1 : ℝ) ^ 2
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (embed3 1 v)]

def slopeMap (v : R2) : S2 :=
  ⟨‖embed3 1 v‖⁻¹ • embed3 1 v, mem_sphere_zero_iff_norm.mpr (by
    have hpos : 0 < ‖embed3 1 v‖ := lt_of_lt_of_le zero_lt_one (norm_embed3_one_ge_one v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])⟩

lemma slopeMap_lipschitz (v₁ v₂ : R2) :
    dist (slopeMap v₁).1 (slopeMap v₂).1 ≤ dist v₁ v₂ := by
  let z₁ : R3 := embed3 1 v₁
  let z₂ : R3 := embed3 1 v₂
  have hz₁ : 1 ≤ ‖z₁‖ := norm_embed3_one_ge_one v₁
  have hz₂ : 1 ≤ ‖z₂‖ := norm_embed3_one_ge_one v₂
  have hz₁_pos : 0 < ‖z₁‖ := by linarith
  have hz₂_pos : 0 < ‖z₂‖ := by linarith
  have hdiff_sq : ‖z₁ - z₂‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by rw [norm_sq_R3, norm_sq_R2]; simp [z₁, z₂]
  have h1 : ‖z₁ - z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 - 2 * inner ℝ z₁ z₂ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm z₁ z₂]
    ring
  have h2 : ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 =
      2 - 2 * (‖z₁‖⁻¹ * ‖z₂‖⁻¹ * inner ℝ z₁ z₂) := by
    have hn₁ : ‖(slopeMap v₁).1‖ = 1 := mem_sphere_zero_iff_norm.mp (slopeMap v₁).2
    have hn₂ : ‖(slopeMap v₂).1‖ = 1 := mem_sphere_zero_iff_norm.mp (slopeMap v₂).2
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (slopeMap v₁).1 (slopeMap v₂).1, hn₁, hn₂]
    have hinner : inner ℝ (slopeMap v₁).1 (slopeMap v₂).1 = ‖z₁‖⁻¹ * ‖z₂‖⁻¹ * inner ℝ z₁ z₂ := by
      simp only [slopeMap, z₁, z₂, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hinner]; ring
  have hprod : ‖z₁‖ * ‖z₂‖ * ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 =
      ‖v₁ - v₂‖ ^ 2 - (‖z₁‖ - ‖z₂‖) ^ 2 := by
    rw [h2, ← hdiff_sq, h1]
    have hne1 : ‖z₁‖ ≠ 0 := hz₁_pos.ne'
    have hne2 : ‖z₂‖ ≠ 0 := hz₂_pos.ne'
    field_simp; ring
  have hsq_le : ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
    have hge1 : 1 ≤ ‖z₁‖ * ‖z₂‖ := by nlinarith
    have hnn : 0 ≤ ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 := sq_nonneg _
    have hsq0 : 0 ≤ (‖z₁‖ - ‖z₂‖) ^ 2 := sq_nonneg _
    nlinarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg ((slopeMap v₁).1 - (slopeMap v₂).1), norm_nonneg (v₁ - v₂)]

def NoTwoIndepSymmDirs (K : Set R3) (c : R3) : Prop :=
  ∀ w₁ w₂ : R3, LinearIndependent ℝ ![w₁, w₂] →
    c + w₁ ∈ K → c - w₁ ∈ K → c + w₂ ∈ K → c - w₂ ∈ K → False

def sliceDirSet (K : Set R3) (m : ℕ) (q : ℝ) : Set S2 :=
  {u : S2 | ∃ c' : R2, ∃ v : R2,
    embed3 q c' ∈ frontier K ∧
    NoTwoIndepSymmDirs K (embed3 q c') ∧
    embed3 q c' + (1 / ((m : ℝ) + 1)) • embed3 1 v ∈ K ∧
    embed3 q c' - (1 / ((m : ℝ) + 1)) • embed3 1 v ∈ K ∧
    (u = slopeMap v ∨ u.1 = -(slopeMap v).1)}

lemma linIndep_embed3_one {a : ℝ} (ha : a ≠ 0) {v₁ v₂ : R2} (hne : v₁ ≠ v₂) :
    LinearIndependent ℝ ![a • embed3 1 v₁, a • embed3 1 v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h2 : g 0 * a + g 1 * a = 0 := by
    have := congrArg (fun x : R3 => x 2) hg; simpa [embed3] using this
  have hsum : g 0 + g 1 = 0 := (mul_eq_zero.mp (by linarith : (g 0 + g 1) * a = 0)).resolve_right ha
  have h0 : g 0 * (a * (v₁ 0 - v₂ 0)) = 0 := by
    have := congrArg (fun x : R3 => x 0) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, embed3_zero, PiLp.zero_apply] at this
    rw [show g 1 = -g 0 by linarith] at this; linarith
  have h1 : g 0 * (a * (v₁ 1 - v₂ 1)) = 0 := by
    have := congrArg (fun x : R3 => x 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, embed3_one, PiLp.zero_apply] at this
    rw [show g 1 = -g 0 by linarith] at this; linarith
  have hg0 : g 0 = 0 := by
    by_contra hg0ne
    have hv0 : v₁ 0 = v₂ 0 := by
      have := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hg0ne)).resolve_left ha; linarith
    have hv1 : v₁ 1 = v₂ 1 := by
      have := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg0ne)).resolve_left ha; linarith
    exact hne (by ext i; fin_cases i <;> assumption)
  intro i; fin_cases i
  · exact hg0
  · change g 1 = 0; linarith

lemma linIndep_horiz_sloped {d : R2} (hd : d ≠ 0) {a : ℝ} (ha : a ≠ 0) (v : R2) :
    LinearIndependent ℝ ![embed3 0 d, a • embed3 1 v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h2 : g 1 * a = 0 := by have := congrArg (fun x : R3 => x 2) hg; simpa [embed3] using this
  have hg1 : g 1 = 0 := (mul_eq_zero.mp h2).resolve_right ha
  have hg0 : g 0 = 0 := by
    by_contra hg0ne
    have h0 : g 0 * d 0 = 0 := by
      have := congrArg (fun x : R3 => x 0) hg
      simpa [hg1, embed3] using this
    have h1 : g 0 * d 1 = 0 := by
      have := congrArg (fun x : R3 => x 1) hg
      simpa [hg1, embed3] using this
    apply hd
    ext i; fin_cases i
    · simpa using (mul_eq_zero.mp h0).resolve_left hg0ne
    · simpa using (mul_eq_zero.mp h1).resolve_left hg0ne
  intro i; fin_cases i
  · exact hg0
  · exact hg1

section Profile2D

def sliceProfile (Q : Set R2) (oq e : R2) (t : ℝ) : ℝ :=
  sSup {y : ℝ | oq + t • rot90 e + y • e ∈ Q}

def sliceStrip (oq : R2) (r₀ : ℝ) (e : R2) : Set R2 :=
  {x : R2 | |inner ℝ (x - oq) (rot90 e)| < r₀ / 2} ∩ {x : R2 | 0 < inner ℝ (x - oq) e}

lemma isOpen_sliceStrip (oq : R2) (r₀ : ℝ) (e : R2) : IsOpen (sliceStrip oq r₀ e) := by
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt
      (Continuous.abs (Continuous.inner (continuous_id.sub continuous_const) continuous_const))
      continuous_const
  · exact isOpen_lt continuous_const
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const)

lemma sliceProfile_strip_int {Q : Set R2} {oq e : R2} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q) (he : ‖e‖ = 1)
    {t y : ℝ} (ht : |t| ≤ 3 / 2 * r₀) (hy0 : 0 ≤ y) (hy1 : y ≤ r₀) :
    oq + t • rot90 e + y • e ∈ interior Q := by
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : oq + t • rot90 e + y • e - oq = t • rot90 e + y • e := by abel
  rw [hsub]
  have hsq : ‖t • rot90 e + y • e‖ ^ 2 = t ^ 2 + y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e (rot90 e), inner_rot90 e, norm_rot90 e, he]
    ring
  have ht2 : t ^ 2 ≤ (3 / 2 * r₀) ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hy2 : y ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hy0 hy1 2
  have hlt : ‖t • rot90 e + y • e‖ ^ 2 < (2 * r₀) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (t • rot90 e + y • e)]

lemma sliceProfile_bdd_nonempty {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t : ℝ} (ht : |t| ≤ 3 / 2 * r₀) :
    BddAbove {y : ℝ | oq + t • rot90 e + y • e ∈ Q} ∧
    {y : ℝ | oq + t • rot90 e + y • e ∈ Q}.Nonempty := by
  constructor
  · refine ⟨R₀, fun y hy => ?_⟩
    have hnorm : ‖oq + t • rot90 e + y • e - oq‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hQ_sub hy
    have hsub : oq + t • rot90 e + y • e - oq = t • rot90 e + y • e := by abel
    rw [hsub] at hnorm
    have hinner : inner ℝ (t • rot90 e + y • e) e = y := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm e (rot90 e), inner_rot90 e, real_inner_self_eq_norm_sq, he]
      ring
    have hcs := abs_real_inner_le_norm (t • rot90 e + y • e) e
    rw [hinner, he, mul_one] at hcs
    linarith [(abs_le.mp hcs).2]
  · exact ⟨r₀, interior_subset (s := Q) (sliceProfile_strip_int hr₀ hball he ht hr₀.le le_rfl)⟩

lemma sliceProfile_mem {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t : ℝ} (ht : |t| ≤ 3 / 2 * r₀) :
    oq + t • rot90 e + sliceProfile Q oq e t • e ∈ Q := by
  obtain ⟨hbdd, hne⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht
  have hcl_set : IsClosed {y : ℝ | oq + t • rot90 e + y • e ∈ Q} :=
    hQ_closed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  exact hcl_set.csSup_mem hne hbdd

lemma sliceProfile_bounds {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t : ℝ} (ht : |t| ≤ 3 / 2 * r₀) :
    r₀ ≤ sliceProfile Q oq e t ∧ sliceProfile Q oq e t ≤ R₀ := by
  obtain ⟨hbdd, hne⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht
  constructor
  · exact le_csSup hbdd (interior_subset (s := Q)
    (sliceProfile_strip_int hr₀ hball he ht hr₀.le le_rfl))
  · refine csSup_le hne (fun y hy => ?_)
    have hnorm : ‖oq + t • rot90 e + y • e - oq‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hQ_sub hy
    have hsub : oq + t • rot90 e + y • e - oq = t • rot90 e + y • e := by abel
    rw [hsub] at hnorm
    have hinner : inner ℝ (t • rot90 e + y • e) e = y := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm e (rot90 e), inner_rot90 e, real_inner_self_eq_norm_sq, he]
      ring
    have hcs := abs_real_inner_le_norm (t • rot90 e + y • e) e
    rw [hinner, he, mul_one] at hcs
    linarith [(abs_le.mp hcs).2]

lemma sliceProfile_concave {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t₁ t₂ α β : ℝ} (ht₁ : |t₁| ≤ 3 / 2 * r₀) (ht₂ : |t₂| ≤ 3 / 2 * r₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂ ≤
      sliceProfile Q oq e (α * t₁ + β * t₂) := by
  have ht_mid : |α * t₁ + β * t₂| ≤ 3 / 2 * r₀ := by
    calc |α * t₁ + β * t₂| ≤ |α * t₁| + |β * t₂| := abs_add_le _ _
      _ = α * |t₁| + β * |t₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      _ ≤ α * (3 / 2 * r₀) + β * (3 / 2 * r₀) := by nlinarith
      _ = 3 / 2 * r₀ := by nlinarith
  obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht_mid
  apply le_csSup hbdd
  have hpt1 := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ht₁
  have hpt2 := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ht₂
  have hcomb : oq + (α * t₁ + β * t₂) • rot90 e +
      (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e =
      α • (oq + t₁ • rot90 e + sliceProfile Q oq e t₁ • e) +
      β • (oq + t₂ • rot90 e + sliceProfile Q oq e t₂ • e) := by
    have h1 : α • oq + β • oq = oq := by rw [← add_smul, hαβ, one_smul]
    calc oq + (α * t₁ + β * t₂) • rot90 e +
          (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e
        = (α • oq + β • oq) + (α * t₁ + β * t₂) • rot90 e +
          (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e := by rw [h1]
      _ = α • (oq + t₁ • rot90 e + sliceProfile Q oq e t₁ • e) +
          β • (oq + t₂ • rot90 e + sliceProfile Q oq e t₂ • e) := by module
  change oq + (α * t₁ + β * t₂) • rot90 e +
    (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e ∈ Q
  rw [hcomb]; exact hQ_conv hpt1 hpt2 hα hβ hαβ

lemma sliceProfile_lip {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ r₀) (ht₂ : |t₂| ≤ r₀) :
    |sliceProfile Q oq e t₂ - sliceProfile Q oq e t₁| ≤ (2 * R₀ / r₀) * |t₂ - t₁| := by
  have h_one_side : ∀ {s₁ s₂ : ℝ}, |s₁| ≤ r₀ → |s₂| ≤ r₀ → s₁ ≠ s₂ →
      sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁ ≤ (2 * R₀ / r₀) * |s₂ - s₁| := by
    intro s₁ s₂ hs₁ hs₂ hne
    let δ : ℝ := |s₂ - s₁|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    let sgn : ℝ := if s₁ < s₂ then 1 else -1
    let s₀ : ℝ := s₁ - (r₀ / 2) * sgn
    have hs₀_abs : |s₀| ≤ 3 / 2 * r₀ := by
      have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      calc |s₀| ≤ |s₁| + |(r₀ / 2) * sgn| := abs_sub s₁ ((r₀ / 2) * sgn)
        _ = |s₁| + r₀ / 2 := by rw [abs_mul, hsgn_abs, mul_one, abs_of_pos (half_pos hr₀)]
        _ ≤ 3 / 2 * r₀ := by linarith
    have hs₁_eq : s₁ = (δ / (δ + r₀ / 2)) * s₀ + ((r₀ / 2) / (δ + r₀ / 2)) * s₂ := by
      have hden_pos : 0 < δ + r₀ / 2 := by positivity
      have hsgn_diff : s₂ - s₁ = sgn * δ := by
        dsimp only [sgn, δ]; split_ifs with hlt
        · rw [one_mul, abs_of_pos (sub_pos.mpr hlt)]
        · push Not at hlt
          rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne hlt hne.symm))]; ring
      dsimp only [s₀]; field_simp; nlinarith [hsgn_diff]
    have hden_pos : 0 < δ + r₀ / 2 := by positivity
    have hconc := sliceProfile_concave hQ_closed hQ_conv hr₀ hball hQ_sub he (t₁ := s₀) (t₂ := s₂)
      hs₀_abs (by linarith) (div_nonneg hδ.le hden_pos.le)
        (div_nonneg (half_pos hr₀).le hden_pos.le)
      (by field_simp)
    rw [← hs₁_eq] at hconc
    have hb0 := sliceProfile_bounds hr₀ hball hQ_sub he hs₀_abs
    have hb1 := sliceProfile_bounds hr₀ hball hQ_sub he (by linarith : |s₁| ≤ 3 / 2 * r₀)
    have hmul := mul_le_mul_of_nonneg_right hconc hden_pos.le
    have hsimp : ((δ / (δ + r₀ / 2)) * sliceProfile Q oq e s₀ +
        (r₀ / 2) / (δ + r₀ / 2) * sliceProfile Q oq e s₂) * (δ + r₀ / 2) =
        δ * sliceProfile Q oq e s₀ + (r₀ / 2) * sliceProfile Q oq e s₂ := by field_simp
    rw [hsimp] at hmul
    have hstep1 : (r₀ / 2) * (sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁) ≤
        δ * (sliceProfile Q oq e s₁ - sliceProfile Q oq e s₀) := by linarith
    have hstep2 : δ * (sliceProfile Q oq e s₁ - sliceProfile Q oq e s₀) ≤ δ * R₀ := by nlinarith
    have hr2 : 0 < r₀ / 2 := half_pos hr₀
    have hdiv : sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁ ≤ (δ * R₀) / (r₀ / 2) :=
      (le_div_iff₀ hr2).mpr (by linarith [le_trans hstep1 hstep2])
    have heq : (δ * R₀) / (r₀ / 2) = (2 * R₀ / r₀) * δ := by field_simp
    linarith
  by_cases heq : t₁ = t₂
  · subst heq; simp
  · rw [abs_le]; constructor
    · have h1 := h_one_side ht₂ ht₁ (Ne.symm heq); rw [abs_sub_comm] at h1; linarith
    · exact h_one_side ht₁ ht₂ heq

lemma sliceProfile_graph {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {p : R2} (hp_fr : p ∈ frontier Q) (hpW : p ∈ sliceStrip oq r₀ e) :
    let t := inner ℝ (p - oq) (rot90 e)
    |t| < r₀ / 2 ∧ p = oq + t • rot90 e + sliceProfile Q oq e t • e := by
  dsimp only
  refine ⟨hpW.1, ?_⟩
  let t := inner ℝ (p - oq) (rot90 e)
  let y := inner ℝ (p - oq) e
  have hp_eq : p = oq + t • rot90 e + y • e := by
    have hdec := decomp_R2 he (p - oq)
    have : p = oq + (p - oq) := by abel
    rw [this, hdec, add_assoc]
  have ht_lt : |t| < r₀ / 2 := hpW.1
  have ht_bound : |t| ≤ 3 / 2 * r₀ := by linarith
  have hpQ : p ∈ Q := (frontier_eq_diff_interior_of_isClosed hQ_closed ▸ hp_fr).1
  obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht_bound
  have hy_le : y ≤ sliceProfile Q oq e t := le_csSup hbdd (by simpa [← hp_eq] using hpQ)
  have hy_pos : 0 < y := hpW.2
  have hy_eq : y = sliceProfile Q oq e t := by
    by_contra hne
    have hy_lt : y < sliceProfile Q oq e t := lt_of_le_of_ne hy_le hne
    have hψ_pos : 0 < sliceProfile Q oq e t := lt_trans hy_pos hy_lt
    have hbase_int : oq + t • rot90 e ∈ interior Q := by
      simpa using sliceProfile_strip_int hr₀ hball he ht_bound le_rfl hr₀.le
    have htop_Q : oq + t • rot90 e + sliceProfile Q oq e t • e ∈ Q :=
      sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ht_bound
    let s : ℝ := 1 - y / sliceProfile Q oq e t
    have hs0 : 0 < s := sub_pos.mpr ((div_lt_one hψ_pos).mpr hy_lt)
    have hs1 : s ≤ 1 := by linarith [div_nonneg hy_pos.le hψ_pos.le]
    have hcomb : p = (1 - s) • (oq + t • rot90 e + sliceProfile Q oq e t • e) +
        s • (oq + t • rot90 e) := by
      have h1ms : 1 - s = y / sliceProfile Q oq e t := by ring
      rw [hp_eq, h1ms, smul_add, smul_smul, div_mul_cancel₀ _ hψ_pos.ne']
      have hadd : (y / sliceProfile Q oq e t) • (oq + t • rot90 e) + s • (oq + t • rot90 e) =
          oq + t • rot90 e := by
        rw [← add_smul, show y / sliceProfile Q oq e t + s = 1 by ring, one_smul]
      calc oq + t • rot90 e + y • e = (oq + t • rot90 e) + y • e := rfl
        _ = ((y / sliceProfile Q oq e t) • (oq + t • rot90 e)
          + s • (oq + t • rot90 e)) + y • e := by
          rw [hadd]
        _ = (y / sliceProfile Q oq e t) • (oq + t • rot90 e) + y • e + s • (oq + t • rot90 e) := by
          abel
    exact hp_fr.2 (hcomb ▸ convex_interior_segment_mem hQ_conv hbase_int htop_Q hs0 hs1)
  rw [← hy_eq]; exact hp_eq

lemma sliceStrip_finite_cover {Q : Set R2} {oq : R2} {r₀ : ℝ}
    (hQ_comp : IsCompact Q) (hoq_int : oq ∈ interior Q) (hr₀ : 0 < r₀) :
    ∃ E_fin : Set R2, E_fin.Finite ∧ (∀ e ∈ E_fin, ‖e‖ = 1) ∧
      frontier Q ⊆ ⋃ e ∈ E_fin, sliceStrip oq r₀ e := by
  have hfrQ_comp : IsCompact (frontier Q) :=
    hQ_comp.of_isClosed_subset isClosed_frontier (by
      rw [frontier_eq_diff_interior_of_isClosed hQ_comp.isClosed]; exact sdiff_subset)
  have hcover_all : frontier Q ⊆ ⋃ e ∈ {e : R2 | ‖e‖ = 1}, sliceStrip oq r₀ e := by
    intro p hp
    have hp_ne : p ≠ oq := fun h => hp.2 (h ▸ hoq_int)
    have hnorm_pos : 0 < ‖p - oq‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne)
    let e : R2 := ‖p - oq‖⁻¹ • (p - oq)
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    rw [mem_iUnion₂]
    refine ⟨e, he, ?_, ?_⟩
    · change |inner ℝ (p - oq) (rot90 e)| < r₀ / 2
      have hpe : p - oq = ‖p - oq‖ • e := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [hpe, real_inner_smul_left, inner_rot90 e, mul_zero, abs_zero]
      exact half_pos hr₀
    · change 0 < inner ℝ (p - oq) e
      have hpe : p - oq = ‖p - oq‖ • e := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [hpe, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      exact hnorm_pos
  obtain ⟨E_fin, hE_sub, hE_fin, hE_cover⟩ :=
    hfrQ_comp.elim_finite_subcover_image (fun e _ => isOpen_sliceStrip oq r₀ e) hcover_all
  exact ⟨E_fin, hE_fin, fun e he => hE_sub he, hE_cover⟩

end Profile2D

end
end Hadwiger3D.SegmentFreeAux

end

/- Background · ELR · Slice -/
section

open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

private lemma slice_setup {K : Set R3} (hK : IsBody K) {m : ℕ} {q : ℝ}
    (hne : (sliceDirSet K m q).Nonempty) :
    let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
    ∃ oq : R2,
      IsCompact Q ∧ Convex ℝ Q ∧ oq ∈ interior Q ∧
      (∀ x' : R2, embed3 q x' ∈ frontier K → x' ∈ frontier Q) := by
  dsimp only
  let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  let step : ℝ := 1 / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  obtain ⟨u₀, c₀', v₀, _, _, hp_plus, hp_minus, _⟩ := hne
  let p_plus := embed3 q c₀' + step • embed3 1 v₀
  let p_minus := embed3 q c₀' - step • embed3 1 v₀
  have hp_plus_2 : q < p_plus 2 := by
    have : p_plus 2 = q + step := by simp [p_plus, embed3]
    linarith
  have hp_minus_2 : p_minus 2 < q := by
    have : p_minus 2 = q - step := by simp [p_minus, embed3]
    linarith
  have hcl : closure (interior K) = K :=
    closure_interior_eq_of_convex hK.isCompact.isClosed hK.convex hK.interior_nonempty
  have exists_int_lt : ∃ y_lo ∈ interior K, y_lo 2 < q := by
    have hmem : p_minus ∈ closure (interior K) := hcl.symm ▸ hp_minus
    rcases Metric.mem_closure_iff.mp hmem (q - p_minus 2) (sub_pos.mpr hp_minus_2) with
      ⟨y, hy_int, hydist⟩
    refine ⟨y, hy_int, ?_⟩
    have hcoord : |p_minus 2 - y 2| ≤ dist p_minus y := by
      rw [dist_eq_norm]
      have hsq := norm_sq_R3 (p_minus - y)
      have hle : (p_minus 2 - y 2) ^ 2 ≤ ‖p_minus - y‖ ^ 2 := by
        simp only [PiLp.sub_apply] at hsq
        nlinarith [sq_nonneg (p_minus 0 - y 0), sq_nonneg (p_minus 1 - y 1)]
      nlinarith [abs_nonneg (p_minus 2 - y 2), sq_abs (p_minus 2 - y 2), norm_nonneg (p_minus - y)]
    rw [abs_le] at hcoord; linarith
  have exists_int_gt : ∃ y_hi ∈ interior K, q < y_hi 2 := by
    have hmem : p_plus ∈ closure (interior K) := hcl.symm ▸ hp_plus
    rcases Metric.mem_closure_iff.mp hmem (p_plus 2 - q) (sub_pos.mpr hp_plus_2) with
      ⟨y, hy_int, hydist⟩
    refine ⟨y, hy_int, ?_⟩
    have hcoord : |p_plus 2 - y 2| ≤ dist p_plus y := by
      rw [dist_eq_norm]
      have hsq := norm_sq_R3 (p_plus - y)
      have hle : (p_plus 2 - y 2) ^ 2 ≤ ‖p_plus - y‖ ^ 2 := by
        simp only [PiLp.sub_apply] at hsq
        nlinarith [sq_nonneg (p_plus 0 - y 0), sq_nonneg (p_plus 1 - y 1)]
      nlinarith [abs_nonneg (p_plus 2 - y 2), sq_abs (p_plus 2 - y 2), norm_nonneg (p_plus - y)]
    rw [abs_le] at hcoord; linarith
  rcases exists_int_lt with ⟨y_lo, hy_lo_int, hy_lo_2⟩
  rcases exists_int_gt with ⟨y_hi, hy_hi_int, hy_hi_2⟩
  let lam : ℝ := (q - y_lo 2) / (y_hi 2 - y_lo 2)
  have hden : 0 < y_hi 2 - y_lo 2 := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hden
  have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
  let p_q : R3 := (1 - lam) • y_lo + lam • y_hi
  have hpq_int : p_q ∈ interior K :=
    hK.convex.interior hy_lo_int hy_hi_int (sub_nonneg.mpr hlam1.le) hlam0.le (by ring)
  have hpq_2 : p_q 2 = q := by
    simp only [p_q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]; field_simp; ring
  let oq : R2 := proj2 p_q
  have hoq_embed : embed3 q oq = p_q := by rw [← hpq_2]; exact embed3_proj2 p_q
  have hQ_closed : IsClosed Q := hK.isCompact.isClosed.preimage (continuous_embed3 q)
  have hQ_conv : Convex ℝ Q := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    change embed3 q (a • x₁ + b • x₂) ∈ K
    rw [embed3_affine_comb q hab x₁ x₂]; exact hK.convex hx₁ hx₂ ha hb hab
  have hQ_bdd : Bornology.IsBounded Q := by
    rcases hK.isCompact.isBounded.subset_closedBall (0 : R3) with ⟨R, hR⟩
    rw [Metric.isBounded_iff_subset_closedBall oq]
    refine ⟨R + ‖oq‖, fun x' hx' => ?_⟩
    have hnorm3 : ‖embed3 q x'‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hx'
    have hnorm2 : ‖x'‖ ≤ ‖embed3 q x'‖ := by
      have hsq3 := norm_sq_R3 (embed3 q x')
      have hsq2 := norm_sq_R2 x'
      simp only [embed3_zero, embed3_one, embed3_two] at hsq3
      nlinarith [sq_nonneg q, norm_nonneg x', norm_nonneg (embed3 q x')]
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖x' - oq‖ ≤ ‖x'‖ + ‖oq‖ := norm_sub_le x' oq
      _ ≤ R + ‖oq‖ := by linarith
  have hQ_comp : IsCompact Q := Metric.isCompact_of_isClosed_isBounded hQ_closed hQ_bdd
  have hoq_int : oq ∈ interior Q := by
    have hopen : IsOpen (embed3 q ⁻¹' interior K) := isOpen_interior.preimage (continuous_embed3 q)
    have hsub : embed3 q ⁻¹' interior K ⊆ Q := fun x hx => interior_subset (s := K) hx
    have hmem : oq ∈ embed3 q ⁻¹' interior K := by change embed3 q oq ∈ interior K; rwa [hoq_embed]
    exact interior_maximal hsub hopen hmem
  refine ⟨oq, hQ_comp, hQ_conv, hoq_int, ?_⟩
  intro x' hx'
  have hx'Q : x' ∈ Q := (frontier_eq_diff_interior_of_isClosed hK.isCompact.isClosed ▸ hx').1
  rw [frontier_eq_diff_interior_of_isClosed hQ_closed]
  refine ⟨hx'Q, fun hx'int => ?_⟩
  have hx'notint : embed3 q x' ∉ interior K := hx'.2
  by_cases heq : x' = oq
  · subst heq; exact hx'notint (hoq_embed.symm ▸ hpq_int)
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx'int
    rcases hx'int with ⟨r, hr, hball⟩
    have hpos : 0 < ‖x' - oq‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    let η : ℝ := r / (2 * ‖x' - oq‖)
    have hη : 0 < η := div_pos hr (by positivity)
    let z' : R2 := x' + η • (x' - oq)
    have hz'Q : z' ∈ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - x' = η • (x' - oq) := by simp [z']
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
      dsimp only [η]; have : ‖x' - oq‖ ≠ 0 := hpos.ne'; field_simp; linarith
    have hden1 : (0 : ℝ) < 1 + η := by positivity
    have hx'_comb : x' = (1 - η / (1 + η)) • z' + (η / (1 + η)) • oq := by
      have h1 : 1 - η / (1 + η) = 1 / (1 + η) := by field_simp; ring
      rw [h1]; dsimp only [z']; rw [smul_add, smul_smul, smul_sub]
      have hc1 : 1 / (1 + η) + 1 / (1 + η) * η = 1 := by field_simp
      have hc2 : 1 / (1 + η) * η = η / (1 + η) := by ring
      rw [hc2]
      calc x' = (1 : ℝ) • x' := (one_smul ℝ x').symm
        _ = (1 / (1 + η) + η / (1 + η)) • x' := by rw [← hc2, hc1]
        _ = (1 / (1 + η)) • x' + ((η / (1 + η)) • x' - (η / (1 + η)) • oq) +
            (η / (1 + η)) • oq := by rw [add_smul]; abel
    have hcomb : embed3 q x' =
        (1 - η / (1 + η)) • embed3 q z' + (η / (1 + η)) • embed3 q oq := by
      conv_lhs => rw [hx'_comb]
      exact embed3_affine_comb q (by ring) z' oq
    have hint : embed3 q x' ∈ interior K := by
      rw [hcomb]
      exact convex_interior_segment_mem hK.convex (hoq_embed.symm ▸ hpq_int) hz'Q
        (div_pos hη hden1) (by rw [div_le_one hden1]; linarith)
    exact hx'notint hint

private lemma convex_comb_symm_left {t₁ t₂ u : ℝ} (hu : u ≠ 0) :
    (1 / 2 + (t₂ - t₁) / (4 * u)) * ((t₁ + t₂) / 2 - u) +
    (1 - (1 / 2 + (t₂ - t₁) / (4 * u))) * ((t₁ + t₂) / 2 + u) = t₁ := by
  field_simp; ring

private lemma convex_comb_symm_right {t₁ t₂ u : ℝ} (hu : u ≠ 0) :
    (1 - (1 / 2 + (t₂ - t₁) / (4 * u))) * ((t₁ + t₂) / 2 - u) +
    (1 / 2 + (t₂ - t₁) / (4 * u)) * ((t₁ + t₂) / 2 + u) = t₂ := by
  field_simp; ring

private lemma h_upper_of_bounds {a b c h M t₁ t₂ x : ℝ}
    (h1 : (a + b) / 2 + h ≤ c) (h2 : c - a ≤ M * (x - t₁)) (h3 : c - b ≤ M * (t₂ - x)) :
    h ≤ M * (t₂ - t₁) / 2 := by linarith

private lemma h_lower_of_bounds {a b c h M t₁ t₂ x : ℝ}
    (h1 : (a + b) / 2 - h ≤ c) (h2 : c - a ≤ M * (x - t₁)) (h3 : c - b ≤ M * (t₂ - x)) :
    -(M * (t₂ - t₁) / 2) ≤ h := by linarith

private lemma norm_sq_bound_of_sh {s h M m1 d L : ℝ}
    (hs2 : s ^ 2 ≤ (d / 2) ^ 2) (hh2 : h ^ 2 ≤ (M * d / 2) ^ 2)
    (hLsq : L ^ 2 = m1 ^ 2 * (1 + M ^ 2)) :
    (2 * m1 * s) ^ 2 + (2 * m1 * h) ^ 2 ≤ (L * d) ^ 2 := by
  nlinarith [sq_nonneg m1]

private lemma slice_slope_s_le {K : Set R3}
    {m : ℕ} {q r₀ R₀ : ℝ} {oq e : R2}
    (hQ_closed : IsClosed {x' : R2 | embed3 q x' ∈ K})
    (hQ_conv : Convex ℝ {x' : R2 | embed3 q x' ∈ K})
    (hr₀ : 0 < r₀)
    (hball : Metric.ball oq (2 * r₀) ⊆ interior {x' : R2 | embed3 q x' ∈ K})
    (hQ_sub : {x' : R2 | embed3 q x' ∈ K} ⊆ Metric.closedBall oq R₀)
    (he : ‖e‖ = 1)
    {t₁ t₂ s : ℝ} (hlt : t₁ < t₂)
    (hts_plus_abs : |(t₁ + t₂) / 2 + s| < r₀)
    (hts_minus_abs : |(t₁ + t₂) / 2 - s| < r₀)
    (hsum_le : sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₂ ≤
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e ((t₁ + t₂) / 2 + s) +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e ((t₁ + t₂) / 2 - s))
    {v₁ : R2}
    (hno2 : NoTwoIndepSymmDirs K (embed3 q (oq + t₁ • rot90 e +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e)))
    (hv₁p : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) +
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K)
    (hv₁m : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) -
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K) :
    |s| ≤ (t₂ - t₁) / 2 := by
  by_contra hs_gt
  push Not at hs_gt
  have hs_pos : 0 < |s| := lt_trans (by linarith) hs_gt
  set Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  set ψ : ℝ → ℝ := sliceProfile Q oq e
  set step : ℝ := 1 / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  set tbar : ℝ := (t₁ + t₂) / 2
  set a_lo : ℝ := tbar - |s|
  set a_hi : ℝ := tbar + |s|
  have ha_lo_abs : |a_lo| ≤ 3 / 2 * r₀ := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have : a_lo = tbar - s := by simp only [a_lo, abs_of_nonneg hs0]
      rw [this]; linarith [hts_minus_abs]
    · have : a_lo = tbar + s := by simp only [a_lo, abs_of_neg hs0, sub_neg_eq_add]
      rw [this]; linarith [hts_plus_abs]
  have ha_hi_abs : |a_hi| ≤ 3 / 2 * r₀ := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have : a_hi = tbar + s := by simp only [a_hi, abs_of_nonneg hs0]
      rw [this]; linarith [hts_plus_abs]
    · have : a_hi = tbar - s := by simp only [a_hi, abs_of_neg hs0, ← sub_eq_add_neg]
      rw [this]; linarith [hts_minus_abs]
  have hsum_eq : ψ a_lo + ψ a_hi = ψ (tbar + s) + ψ (tbar - s) := by
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [show a_lo = tbar - s by simp [a_lo, abs_of_nonneg hs0],
        show a_hi = tbar + s by simp [a_hi, abs_of_nonneg hs0], add_comm]
    · rw [show a_lo = tbar + s by simp [a_lo, abs_of_neg hs0, sub_neg_eq_add],
        show a_hi = tbar - s by simp [a_hi, abs_of_neg hs0, ← sub_eq_add_neg]]
  set μ : ℝ := 1 / 2 + (t₂ - t₁) / (4 * |s|) with hμ_def
  have hμ_gt : 1 / 2 < μ := by
    have : 0 < (t₂ - t₁) / (4 * |s|) := div_pos (by linarith) (by positivity)
    linarith [hμ_def]
  have hμ_lt : μ < 1 := by
    have : (t₂ - t₁) / (4 * |s|) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith [hμ_def]
  have ht1_comb : μ * a_lo + (1 - μ) * a_hi = t₁ := convex_comb_symm_left hs_pos.ne'
  have ht2_comb : (1 - μ) * a_lo + μ * a_hi = t₂ := convex_comb_symm_right hs_pos.ne'
  have hconc1 : μ * ψ a_lo + (1 - μ) * ψ a_hi ≤ ψ t₁ := by
    rw [← ht1_comb]
    exact sliceProfile_concave hQ_closed hQ_conv hr₀ hball hQ_sub he
      ha_lo_abs ha_hi_abs (by linarith) (by linarith) (by ring)
  have hconc2 : (1 - μ) * ψ a_lo + μ * ψ a_hi ≤ ψ t₂ := by
    rw [← ht2_comb]
    exact sliceProfile_concave hQ_closed hQ_conv hr₀ hball hQ_sub he
      ha_lo_abs ha_hi_abs (by linarith) (by linarith) (by ring)
  have hψ1_eq : ψ t₁ = μ * ψ a_lo + (1 - μ) * ψ a_hi := by linarith
  let c₁ : R2 := oq + t₁ • rot90 e + ψ t₁ • e
  let p_lo : R2 := oq + a_lo • rot90 e + ψ a_lo • e
  let p_hi : R2 := oq + a_hi • rot90 e + ψ a_hi • e
  have hp_lo_Q : p_lo ∈ Q := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ha_lo_abs
  have hp_hi_Q : p_hi ∈ Q := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ha_hi_abs
  have hc1_eq : c₁ = μ • p_lo + (1 - μ) • p_hi := by
    dsimp only [c₁, p_lo, p_hi]; rw [hψ1_eq, ← ht1_comb]
    have h1 : μ • oq + (1 - μ) • oq = oq := by rw [← add_smul]; simp
    calc oq + (μ * a_lo + (1 - μ) * a_hi) • rot90 e + (μ * ψ a_lo + (1 - μ) * ψ a_hi) • e
        = (μ • oq + (1 - μ) • oq) + (μ * a_lo + (1 - μ) * a_hi) • rot90 e +
          (μ * ψ a_lo + (1 - μ) * ψ a_hi) • e := by rw [h1]
      _ = μ • (oq + a_lo • rot90 e + ψ a_lo • e) +
          (1 - μ) • (oq + a_hi • rot90 e + ψ a_hi • e) := by module
  let d : R2 := (1 - μ) • (p_hi - p_lo)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hinner := congrArg (fun x : R2 => inner ℝ x (rot90 e)) hd0
    have hcalc : inner ℝ (p_hi - p_lo) (rot90 e) = 2 * |s| := by
      have hsub : p_hi - p_lo = (a_hi - a_lo) • rot90 e + (ψ a_hi - ψ a_lo) • e := by
        dsimp only [p_hi, p_lo]; module
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_rot90 e, he, inner_rot90 e,
        show a_hi - a_lo = 2 * |s| by simp [a_hi, a_lo]; ring]
      ring
    simp only [d, real_inner_smul_left, hcalc, inner_zero_left] at hinner
    nlinarith [show 0 < 1 - μ by linarith]
  have hc1_plus_Q : c₁ + d ∈ Q := by
    have hrew : c₁ + d = (2 * μ - 1) • p_lo + (2 - 2 * μ) • p_hi := by
      rw [hc1_eq]; dsimp only [d]; module
    rw [hrew]; exact hQ_conv hp_lo_Q hp_hi_Q (by linarith) (by linarith) (by ring)
  have hc1_minus_Q : c₁ - d ∈ Q := by
    have hrew : c₁ - d = p_lo := by rw [hc1_eq]; dsimp only [d]; module
    rw [hrew]; exact hp_lo_Q
  have hc1_plus_K : embed3 q c₁ + embed3 0 d ∈ K := by rw [← embed3_add, add_zero]; exact hc1_plus_Q
  have hc1_minus_K : embed3 q c₁ - embed3 0 d ∈ K := by
    rw [← embed3_sub, sub_zero]
    exact hc1_minus_Q
  exact hno2 (embed3 0 d) (step • embed3 1 v₁)
    (linIndep_horiz_sloped hd_ne hstep_pos.ne' v₁)
    hc1_plus_K hc1_minus_K hv₁p hv₁m

private lemma slice_midpoint_mem {K : Set R3} (hK_conv : Convex ℝ K)
    {q step t₁ t₂ y₁ y₂ s h : ℝ} {oq e v₁ v₂ : R2} (he : ‖e‖ = 1)
    (h1 : embed3 q (oq + t₁ • rot90 e + y₁ • e) + step • embed3 1 v₁ ∈ K)
    (h2 : embed3 q (oq + t₂ • rot90 e + y₂ • e) - step • embed3 1 v₂ ∈ K)
    (hs : s = (1 / 2 * step) * inner ℝ (v₁ - v₂) (rot90 e))
    (hh : h = (1 / 2 * step) * inner ℝ (v₁ - v₂) e) :
    embed3 q (oq + ((t₁ + t₂) / 2 + s) • rot90 e + ((y₁ + y₂) / 2 + h) • e) ∈ K := by
  have hmidK : (1 / 2 : ℝ) • (embed3 q (oq + t₁ • rot90 e + y₁ • e) + step • embed3 1 v₁) +
      (1 / 2 : ℝ) • (embed3 q (oq + t₂ • rot90 e + y₂ • e) - step • embed3 1 v₂) ∈ K :=
    hK_conv h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have hdv_eq : (1 / 2 : ℝ) • (step • (v₁ - v₂)) = s • rot90 e + h • e := by
    rw [smul_smul, hs, hh]
    conv_lhs => rw [decomp_R2 he (v₁ - v₂)]
    rw [smul_add, smul_smul, smul_smul]
  have hpt2 : oq + ((t₁ + t₂) / 2 + s) • rot90 e + ((y₁ + y₂) / 2 + h) • e =
      (1 / 2 : ℝ) • (oq + t₁ • rot90 e + y₁ • e) +
      (1 / 2 : ℝ) • (oq + t₂ • rot90 e + y₂ • e) + (1 / 2 : ℝ) • (step • (v₁ - v₂)) := by
    rw [hdv_eq]; module
  have heq : embed3 q (oq + ((t₁ + t₂) / 2 + s) • rot90 e + ((y₁ + y₂) / 2 + h) • e) =
      (1 / 2 : ℝ) • (embed3 q (oq + t₁ • rot90 e + y₁ • e) + step • embed3 1 v₁) +
      (1 / 2 : ℝ) • (embed3 q (oq + t₂ • rot90 e + y₂ • e) - step • embed3 1 v₂) := by
    rw [hpt2]; ext i; fin_cases i <;> (simp [embed3]; ring)
  rwa [heq]

private lemma slice_slope_lip_lt {K : Set R3} (hK : IsBody K)
    {m : ℕ} {q r₀ R₀ : ℝ} {oq e : R2}
    (hQ_closed : IsClosed {x' : R2 | embed3 q x' ∈ K})
    (hQ_conv : Convex ℝ {x' : R2 | embed3 q x' ∈ K})
    (hr₀ : 0 < r₀) (hR₀ : 0 < R₀)
    (hball : Metric.ball oq (2 * r₀) ⊆ interior {x' : R2 | embed3 q x' ∈ K})
    (hQ_sub : {x' : R2 | embed3 q x' ∈ K} ⊆ Metric.closedBall oq R₀)
    (he : ‖e‖ = 1)
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (ht₁ : t₁ ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2)) (ht₂ : t₂ ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2))
    {v₁ v₂ : R2}
    (hno2 : NoTwoIndepSymmDirs K (embed3 q (oq + t₁ • rot90 e +
      sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e)))
    (hv₁p : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) +
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K)
    (hv₁m : embed3 q (oq + t₁ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₁ • e) -
      (1 / ((m : ℝ) + 1)) • embed3 1 v₁ ∈ K)
    (hv₂p : embed3 q (oq + t₂ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₂ • e) +
      (1 / ((m : ℝ) + 1)) • embed3 1 v₂ ∈ K)
    (hv₂m : embed3 q (oq + t₂ • rot90 e + sliceProfile {x' : R2 | embed3 q x' ∈ K} oq e t₂ • e) -
      (1 / ((m : ℝ) + 1)) • embed3 1 v₂ ∈ K)
    (hdv_norm : ‖v₁ - v₂‖ < ((m : ℝ) + 1) * r₀) :
    dist (slopeMap v₁).1 (slopeMap v₂).1 ≤
      (((m : ℝ) + 1) * Real.sqrt (1 + (2 * R₀ / r₀) ^ 2)) * (t₂ - t₁) := by
  let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  let ψ : ℝ → ℝ := sliceProfile Q oq e
  let M : ℝ := 2 * R₀ / r₀
  let L : ℝ := ((m : ℝ) + 1) * Real.sqrt (1 + M ^ 2)
  let tbar : ℝ := (t₁ + t₂) / 2
  have ht₁_abs : |t₁| < r₀ / 2 := abs_lt.mpr ht₁
  have ht₂_abs : |t₂| < r₀ / 2 := abs_lt.mpr ht₂
  have htbar_abs : |tbar| < r₀ / 2 := by
    dsimp only [tbar]; rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hden_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  let s : ℝ := inner ℝ (v₁ - v₂) (rot90 e) / (2 * ((m : ℝ) + 1))
  let h : ℝ := inner ℝ (v₁ - v₂) e / (2 * ((m : ℝ) + 1))
  have hs_abs : |s| < r₀ / 2 := by
    have hcs := abs_real_inner_le_norm (v₁ - v₂) (rot90 e)
    rw [norm_rot90 e, he, mul_one] at hcs
    dsimp only [s]; rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]; linarith
  have hts_plus_abs : |tbar + s| < r₀ := by
    calc |tbar + s| ≤ |tbar| + |s| := abs_add_le _ _
      _ < r₀ / 2 + r₀ / 2 := add_lt_add htbar_abs hs_abs
      _ = r₀ := by ring
  have hts_minus_abs : |tbar - s| < r₀ := by
    calc |tbar - s| ≤ |tbar| + |s| := abs_sub _ _
      _ < r₀ / 2 + r₀ / 2 := add_lt_add htbar_abs hs_abs
      _ = r₀ := by ring
  have hz_plus_Q : oq + (tbar + s) • rot90 e + ((ψ t₁ + ψ t₂) / 2 + h) • e ∈ Q := by
    apply slice_midpoint_mem hK.convex he hv₁p hv₂m
    · dsimp only [s]; simp only [div_eq_mul_inv, mul_inv]; ring
    · dsimp only [h]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hz_minus_Q : oq + (tbar - s) • rot90 e + ((ψ t₁ + ψ t₂) / 2 - h) • e ∈ Q := by
    have hmem := slice_midpoint_mem hK.convex he hv₂p hv₁m
      (s := -s) (h := -h)
      (by dsimp only [s]
          rw [← neg_sub v₁ v₂, inner_neg_left]
          simp only [div_eq_mul_inv, mul_inv]
          ring)
      (by dsimp only [h]
          rw [← neg_sub v₁ v₂, inner_neg_left]
          simp only [div_eq_mul_inv, mul_inv]
          ring)
    have ht_eq : (t₂ + t₁) / 2 + -s = tbar - s := by dsimp only [tbar]; ring
    have hy_eq : (ψ t₂ + ψ t₁) / 2 + -h = (ψ t₁ + ψ t₂) / 2 - h := by ring
    change embed3 q _ ∈ K; rwa [← ht_eq, ← hy_eq]
  have hle_plus : (ψ t₁ + ψ t₂) / 2 + h ≤ ψ (tbar + s) := by
    obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he
      (by linarith : |tbar + s| ≤ 3 / 2 * r₀)
    exact le_csSup hbdd hz_plus_Q
  have hle_minus : (ψ t₁ + ψ t₂) / 2 - h ≤ ψ (tbar - s) := by
    obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he
      (by linarith : |tbar - s| ≤ 3 / 2 * r₀)
    exact le_csSup hbdd hz_minus_Q
  have hs_le : |s| ≤ (t₂ - t₁) / 2 :=
    slice_slope_s_le hQ_closed hQ_conv hr₀ hball hQ_sub he hlt hts_plus_abs hts_minus_abs
      (by linarith only [hle_plus, hle_minus] : ψ t₁ + ψ t₂ ≤ ψ (tbar + s) + ψ (tbar - s))
      hno2 hv₁p hv₁m
  have htbar_p_lo : t₁ ≤ tbar + s := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).1]
  have htbar_p_hi : tbar + s ≤ t₂ := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).2]
  have htbar_m_lo : t₁ ≤ tbar - s := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).2]
  have htbar_m_hi : tbar - s ≤ t₂ := by dsimp only [tbar]; linarith [(abs_le.mp hs_le).1]
  have hlip_p1 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₁) (t₂ := tbar + s) (by linarith) (by linarith)
  have hlip_p2 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₂) (t₂ := tbar + s) (by linarith) (by linarith)
  have hlip_m1 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₁) (t₂ := tbar - s) (by linarith) (by linarith)
  have hlip_m2 := sliceProfile_lip hQ_closed hQ_conv hr₀ hball hQ_sub he
    (t₁ := t₂) (t₂ := tbar - s) (by linarith) (by linarith)
  have hh_upper : h ≤ M * (t₂ - t₁) / 2 := by
    have hp1 : ψ (tbar + s) - ψ t₁ ≤ M * ((tbar + s) - t₁) := by
      have := (abs_le.mp hlip_p1).2; rwa [abs_of_nonneg (sub_nonneg.mpr htbar_p_lo)] at this
    have hp2 : ψ (tbar + s) - ψ t₂ ≤ M * (t₂ - (tbar + s)) := by
      have := (abs_le.mp hlip_p2).2
      rwa [abs_of_nonpos (sub_nonpos.mpr htbar_p_hi), neg_sub] at this
    exact h_upper_of_bounds hle_plus hp1 hp2
  have hh_lower : -(M * (t₂ - t₁) / 2) ≤ h := by
    have hm1 : ψ (tbar - s) - ψ t₁ ≤ M * ((tbar - s) - t₁) := by
      have := (abs_le.mp hlip_m1).2; rwa [abs_of_nonneg (sub_nonneg.mpr htbar_m_lo)] at this
    have hm2 : ψ (tbar - s) - ψ t₂ ≤ M * (t₂ - (tbar - s)) := by
      have := (abs_le.mp hlip_m2).2
      rwa [abs_of_nonpos (sub_nonpos.mpr htbar_m_hi), neg_sub] at this
    exact h_lower_of_bounds hle_minus hm1 hm2
  have hh_abs : |h| ≤ M * (t₂ - t₁) / 2 := abs_le.mpr ⟨hh_lower, hh_upper⟩
  have hdv_sq : ‖v₁ - v₂‖ ^ 2 ≤ (L * (t₂ - t₁)) ^ 2 := by
    rw [norm_sq_decomp_R2 he (v₁ - v₂)]
    have h1 : inner ℝ (v₁ - v₂) (rot90 e) = 2 * ((m : ℝ) + 1) * s := by
      dsimp only [s]; exact (mul_div_cancel₀ _ hden_pos.ne').symm
    have h2 : inner ℝ (v₁ - v₂) e = 2 * ((m : ℝ) + 1) * h := by
      dsimp only [h]; exact (mul_div_cancel₀ _ hden_pos.ne').symm
    rw [h1, h2]
    have hs2 : s ^ 2 ≤ ((t₂ - t₁) / 2) ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs_le 2
    have hh2 : h ^ 2 ≤ (M * (t₂ - t₁) / 2) ^ 2 := by
      rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg h) hh_abs 2
    have hLsq : L ^ 2 = ((m : ℝ) + 1) ^ 2 * (1 + M ^ 2) := by
      dsimp only [L]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact norm_sq_bound_of_sh hs2 hh2 hLsq
  have hL_nonneg : 0 ≤ L := by positivity
  have hdv_le : ‖v₁ - v₂‖ ≤ L * (t₂ - t₁) :=
    le_of_sq_le_sq hdv_sq (mul_nonneg hL_nonneg (sub_nonneg.mpr hlt.le))
  calc dist (slopeMap v₁).1 (slopeMap v₂).1 ≤ dist v₁ v₂ := slopeMap_lipschitz v₁ v₂
    _ = ‖v₁ - v₂‖ := dist_eq_norm v₁ v₂
    _ ≤ L * (t₂ - t₁) := hdv_le

theorem sliceDirSet_measure_zero
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    {K : Set R3} (hK : IsBody K) (m : ℕ) (q : ℝ) :
    σSphere (sliceDirSet K m q) = 0 := by
  by_cases hempty : (sliceDirSet K m q).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
  let Q : Set R2 := {x' : R2 | embed3 q x' ∈ K}
  obtain ⟨oq, hQ_comp, hQ_conv, hoq_int, hfr_of_embed_fr⟩ := slice_setup hK hempty
  have hQ_closed : IsClosed Q := hQ_comp.isClosed
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.ball oq (2 * r₀) ⊆ interior Q := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hoq_int
    rcases hoq_int with ⟨r, hr, hball⟩
    refine ⟨r / 4, by positivity, ?_⟩
    exact interior_maximal ((Metric.ball_subset_ball (by linarith)).trans hball) isOpen_ball
  rcases hr₀_ex with ⟨r₀, hr₀, hball_int⟩
  rcases hQ_comp.isBounded.subset_closedBall oq with ⟨R₁, hQ_sub1⟩
  let R₀ : ℝ := max R₁ (2 * r₀)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hQ_sub : Q ⊆ Metric.closedBall oq R₀ :=
    hQ_sub1.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨E_fin, hE_fin, hE_sub, hE_cover⟩ := sliceStrip_finite_cover hQ_comp hoq_int hr₀
  let step : ℝ := 1 / ((m : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  let GoodPt : R2 → Prop := fun c' =>
    embed3 q c' ∈ frontier K ∧
    NoTwoIndepSymmDirs K (embed3 q c') ∧
    ∃ v : R2,
      embed3 q c' + step • embed3 1 v ∈ K ∧
      embed3 q c' - step • embed3 1 v ∈ K
  let vFn : R2 → R2 := fun c' =>
    Classical.epsilon (fun v : R2 =>
      embed3 q c' + step • embed3 1 v ∈ K ∧
      embed3 q c' - step • embed3 1 v ∈ K)
  have hvFn_spec : ∀ {c' : R2}, GoodPt c' →
      embed3 q c' + step • embed3 1 (vFn c') ∈ K ∧
      embed3 q c' - step • embed3 1 (vFn c') ∈ K := fun hc =>
    Classical.epsilon_spec hc.2.2
  have hvFn_uniq : ∀ {c' v : R2}, GoodPt c' →
      embed3 q c' + step • embed3 1 v ∈ K →
      embed3 q c' - step • embed3 1 v ∈ K →
      v = vFn c' := by
    intro c' v hc hp hm; by_contra hne
    have hsp := hvFn_spec hc
    exact hc.2.1 (step • embed3 1 v) (step • embed3 1 (vFn c'))
      (linIndep_embed3_one hstep_pos.ne' hne) hp hm hsp.1 hsp.2
  let rad : ℝ := ((m : ℝ) + 1) * r₀ / 2
  have hrad_pos : 0 < rad := by positivity
  let ratPt : ℚ × ℚ → R2 := fun p => WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
  have hrat_cover : ∀ v : R2, ∃ p : ℚ × ℚ, v ∈ Metric.ball (ratPt p) rad := by
    intro v
    have hε : 0 < rad / 2 := half_pos hrad_pos
    obtain ⟨q₀, hq₀l, hq₀r⟩ := exists_rat_btwn (sub_lt_self (v 0) hε)
    obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (sub_lt_self (v 1) hε)
    refine ⟨(q₀, q₁), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖v - ratPt (q₀, q₁)‖ ^ 2 < rad ^ 2 := by
      rw [norm_sq_R2]
      change (v 0 - (q₀ : ℝ)) ^ 2 + (v 1 - (q₁ : ℝ)) ^ 2 < rad ^ 2
      have h0 : (v 0 - (q₀ : ℝ)) ^ 2 < (rad / 2) ^ 2 := by nlinarith
      have h1 : (v 1 - (q₁ : ℝ)) ^ 2 < (rad / 2) ^ 2 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg (v - ratPt (q₀, q₁))]
  let cCurve : R2 → ℝ → R2 := fun e t => oq + t • rot90 e + sliceProfile Q oq e t • e
  let Tset : R2 → ℚ × ℚ → Set ℝ := fun e p =>
    {t : ℝ | t ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2) ∧ GoodPt (cCurve e t) ∧
      vFn (cCurve e t) ∈ Metric.ball (ratPt p) rad}
  let Fmap : R2 → ℝ → S2 := fun e t => slopeMap (vFn (cCurve e t))
  have hpiece_zero : ∀ e ∈ E_fin, ∀ p : ℚ × ℚ,
      σSphere {u : S2 | ∃ t ∈ Tset e p, u = Fmap e t ∨ u.1 = -(Fmap e t).1} = 0 := by
    intro e he_mem p
    have he : ‖e‖ = 1 := hE_sub e he_mem
    let L : ℝ := ((m : ℝ) + 1) * Real.sqrt (1 + (2 * R₀ / r₀) ^ 2)
    have hL : 0 ≤ L := by positivity
    have hT_sub : Tset e p ⊆ Set.Icc (-(r₀ / 2)) (r₀ / 2) := fun _ ht => ⟨ht.1.1.le, ht.1.2.le⟩
    have hLip : ∀ t₁ ∈ Tset e p, ∀ t₂ ∈ Tset e p,
        dist (Fmap e t₁).1 (Fmap e t₂).1 ≤ L * |t₁ - t₂| := by
      have hLip_lt : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Tset e p → t₂ ∈ Tset e p → t₁ < t₂ →
          dist (Fmap e t₁).1 (Fmap e t₂).1 ≤ L * (t₂ - t₁) := by
        intro t₁ t₂ ht₁ ht₂ hlt
        have hdv_norm : ‖vFn (cCurve e t₁) - vFn (cCurve e t₂)‖ < ((m : ℝ) + 1) * r₀ := by
          have h1 : dist (vFn (cCurve e t₁)) (ratPt p) < rad := ht₁.2.2
          have h2 : dist (vFn (cCurve e t₂)) (ratPt p) < rad := ht₂.2.2
          have htri := dist_triangle (vFn (cCurve e t₁)) (ratPt p) (vFn (cCurve e t₂))
          rw [dist_comm (ratPt p), dist_eq_norm] at htri
          dsimp only [rad] at h1 h2; linarith
        have hsp₁ := hvFn_spec ht₁.2.1
        have hsp₂ := hvFn_spec ht₂.2.1
        exact slice_slope_lip_lt hK hQ_closed hQ_conv hr₀ hR₀_pos hball_int hQ_sub he hlt
          ht₁.1 ht₂.1 ht₁.2.1.2.1 hsp₁.1 hsp₁.2 hsp₂.1 hsp₂.2 hdv_norm
      intro t₁ ht₁ t₂ ht₂
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · have := hLip_lt ht₁ ht₂ hlt; rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      · simp
      · have := hLip_lt ht₂ ht₁ hgt; rwa [dist_comm, abs_of_pos (sub_pos.mpr hgt)]
    exact lipschitz_sphere_outer_measure_zero_of_cap hcap (by linarith : -(r₀ / 2) < r₀ / 2)
      hL hT_sub hLip
  have hsub_union : sliceDirSet K m q ⊆
      ⋃ e ∈ E_fin, ⋃ p : ℚ × ℚ, {u : S2 | ∃ t ∈ Tset e p, u = Fmap e t ∨ u.1 = -(Fmap e t).1} := by
    rintro u ⟨c', v, hc'_fr, hc'_no2, hp, hm, hu⟩
    have hc'_good : GoodPt c' := ⟨hc'_fr, hc'_no2, v, hp, hm⟩
    have hv_eq : v = vFn c' := hvFn_uniq hc'_good hp hm
    have hc'_frQ : c' ∈ frontier Q := hfr_of_embed_fr c' hc'_fr
    rcases mem_iUnion₂.mp (hE_cover hc'_frQ) with ⟨e, he_mem, hc'_W⟩
    have he : ‖e‖ = 1 := hE_sub e he_mem
    obtain ⟨ht_abs, hc'_eq⟩ := sliceProfile_graph hQ_closed hQ_conv hr₀ hball_int hQ_sub he
      hc'_frQ hc'_W
    let t := inner ℝ (c' - oq) (rot90 e)
    obtain ⟨p, hp_ball⟩ := hrat_cover (vFn c')
    rw [mem_iUnion₂]; refine ⟨e, he_mem, ?_⟩
    rw [mem_iUnion]; refine ⟨p, t, ?_, ?_⟩
    · refine ⟨abs_lt.mp ht_abs, ?_, ?_⟩
      · simpa [cCurve, t, ← hc'_eq] using hc'_good
      · simpa [cCurve, t, ← hc'_eq] using hp_ball
    · simpa [Fmap, cCurve, t, ← hc'_eq, ← hv_eq] using hu
  have hnull_union : σSphere (⋃ e ∈ E_fin, ⋃ p : ℚ × ℚ,
      {u : S2 | ∃ t ∈ Tset e p, u = Fmap e t ∨ u.1 = -(Fmap e t).1}) = 0 := by
    refine (measure_biUnion_null_iff hE_fin.countable).mpr (fun e he => ?_)
    exact measure_iUnion_null (fun p => hpiece_zero e he p)
  exact measure_mono_null hsub_union hnull_union

end
end Hadwiger3D.SegmentFreeAux

end

/- Background · ELR · SegmentFree -/
section

open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

theorem segFreeSet_measurable {K : Set R3} (hK : IsBody K) :
    MeasurableSet (segFreeSet K) := by
  let B : ℕ → Set S2 := fun m =>
    {u : S2 | ∃ a ∈ frontier K, ∃ b ∈ frontier K, ∃ ℓ : ℝ,
      1 / ((m : ℝ) + 1) ≤ ℓ ∧ b - a = ℓ • u.1 ∧ segment ℝ a b ⊆ frontier K}
  have hcompl : (segFreeSet K)ᶜ = ⋃ m : ℕ, B m := by
    ext u
    simp only [mem_compl_iff, segFreeSet, mem_ofPred_eq, SegFree, not_forall,
      Classical.not_not, mem_iUnion]
    constructor
    · rintro ⟨a, ha, b, hb, hne, hseg, t, ht⟩
      have ht_ne : t ≠ 0 := by
        intro ht0; rw [ht0, zero_smul] at ht; exact hne (sub_eq_zero.mp ht).symm
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (-t))
        refine ⟨m, b, hb, a, ha, -t, ?_, ?_, ?_⟩
        · have hpos : 0 < -t := neg_pos.mpr ht_neg
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          have h2 := (div_lt_iff₀ hpos).mp (by linarith : 1 / (-t) < (m : ℝ) + 1)
          linarith
        · rw [neg_smul, ← ht]; abel
        · rwa [segment_symm]
      · obtain ⟨m, hm⟩ := exists_nat_gt (1 / t)
        refine ⟨m, a, ha, b, hb, t, ?_, ht, hseg⟩
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have h2 := (div_lt_iff₀ ht_pos).mp (by linarith : 1 / t < (m : ℝ) + 1)
        linarith
    · rintro ⟨m, a, ha, b, hb, ℓ, hℓ, hba, hseg⟩
      have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
      have hne : a ≠ b := by
        intro heq; subst heq
        have h0 : ℓ • u.1 = 0 := by simpa using hba.symm
        rcases smul_eq_zero.mp h0 with hℓ0 | hu0
        · exact hℓ_pos.ne' hℓ0
        · have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
          rw [hu0, norm_zero] at h1; norm_num at h1
      exact ⟨a, ha, b, hb, hne, hseg, ℓ, hba⟩
  have hfr_comp : IsCompact (frontier K) :=
    hK.isCompact.of_isClosed_subset isClosed_frontier (by
      rw [frontier_eq_diff_interior_of_isClosed hK.isCompact.isClosed]; exact sdiff_subset)
  have hB_closed : ∀ m : ℕ, IsClosed (B m) := by
    intro m
    rw [← isSeqClosed_iff_isClosed]
    intro us u hus hu_tend
    choose a ha b hb ℓ hℓ hba hseg using hus
    have hpair_mem : ∀ k : ℕ, (a k, b k) ∈ frontier K ×ˢ frontier K := fun k => ⟨ha k, hb k⟩
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, φ, hφ_mono, hφ_tend⟩ :=
      (hfr_comp.prod hfr_comp).tendsto_subseq hpair_mem
    have ha_tend : Filter.Tendsto (fun k => a (φ k)) Filter.atTop (𝓝 a₀) :=
      (continuous_fst.tendsto _).comp hφ_tend
    have hb_tend : Filter.Tendsto (fun k => b (φ k)) Filter.atTop (𝓝 b₀) :=
      (continuous_snd.tendsto _).comp hφ_tend
    have hu_sub : Filter.Tendsto (fun k => (us (φ k)).1) Filter.atTop (𝓝 u.1) :=
      (continuous_subtype_val.tendsto u).comp (hu_tend.comp hφ_mono.tendsto_atTop)
    have hℓ_eq : ∀ k, ℓ k = ‖b k - a k‖ := by
      intro k
      have hℓ0 : 0 ≤ ℓ k := le_trans (by positivity) (hℓ k)
      have hu1 : ‖(us k).1‖ = 1 := mem_sphere_zero_iff_norm.mp (us k).2
      rw [hba k, norm_smul, Real.norm_eq_abs, abs_of_nonneg hℓ0, hu1, mul_one]
    have hℓ_tend : Filter.Tendsto (fun k => ℓ (φ k)) Filter.atTop (𝓝 ‖b₀ - a₀‖) := by
      simpa [← hℓ_eq] using (hb_tend.sub ha_tend).norm
    have hℓ₀_ge : 1 / ((m : ℝ) + 1) ≤ ‖b₀ - a₀‖ :=
      ge_of_tendsto hℓ_tend (Filter.Eventually.of_forall (fun k => hℓ (φ k)))
    have hba₀ : b₀ - a₀ = ‖b₀ - a₀‖ • u.1 := by
      have h1' : Filter.Tendsto (fun k => ℓ (φ k) • (us (φ k)).1) Filter.atTop (𝓝 (b₀ - a₀)) := by
        simpa [← hba] using hb_tend.sub ha_tend
      exact tendsto_nhds_unique h1' (hℓ_tend.smul hu_sub)
    have hseg₀ : segment ℝ a₀ b₀ ⊆ frontier K := by
      rintro x ⟨s, t, hs, ht, hst, rfl⟩
      have hseq_mem : ∀ k, s • a (φ k) + t • b (φ k) ∈ frontier K := fun k =>
        hseg (φ k) ⟨s, t, hs, ht, hst, rfl⟩
      exact isClosed_frontier.mem_of_tendsto
        ((ha_tend.const_smul s).add (hb_tend.const_smul t))
        (Filter.Eventually.of_forall hseq_mem)
    exact ⟨a₀, ha₀, b₀, hb₀, ‖b₀ - a₀‖, hℓ₀_ge, hba₀, hseg₀⟩
  rw [← MeasurableSet.compl_iff, hcompl]
  exact MeasurableSet.iUnion fun m => (hB_closed m).measurableSet

lemma segFreeSet_translate (K : Set R3) (p : R3) :
    segFreeSet ((fun x => x + p) '' K) = segFreeSet K := by
  let h : R3 ≃ₜ R3 := Homeomorph.addRight p
  have hfr : frontier ((fun x => x + p) '' K) = (fun x => x + p) '' frontier K := by
    simpa [h] using (h.image_frontier K).symm
  ext w
  simp only [segFreeSet, mem_ofPred_eq, SegFree]
  constructor
  · intro hw a ha b hb hne hseg hpar
    have ha' : a + p ∈ frontier ((fun x => x + p) '' K) := hfr ▸ ⟨a, ha, rfl⟩
    have hb' : b + p ∈ frontier ((fun x => x + p) '' K) := hfr ▸ ⟨b, hb, rfl⟩
    have hne' : a + p ≠ b + p := fun h => hne (add_right_cancel h)
    have hseg' : segment ℝ (a + p) (b + p) ⊆ frontier ((fun x => x + p) '' K) := by
      rintro y ⟨s, t, hs, ht, hst, rfl⟩
      rw [hfr]
      refine ⟨s • a + t • b, hseg ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
      rw [smul_add, smul_add]
      have hp : s • p + t • p = p := by rw [← add_smul, hst, one_smul]
      calc s • a + t • b + p = s • a + t • b + (s • p + t • p) := by rw [hp]
        _ = s • a + s • p + (t • b + t • p) := by abel
    exact hw (a + p) ha' (b + p) hb' hne' hseg' (by simpa [add_sub_add_right_eq_sub] using hpar)
  · intro hw a' ha' b' hb' hne' hseg' hpar'
    rw [hfr] at ha' hb'
    rcases ha' with ⟨a, ha, rfl⟩; rcases hb' with ⟨b, hb, rfl⟩
    have hne : a ≠ b := fun h => hne' (congrArg (· + p) h)
    have hseg : segment ℝ a b ⊆ frontier K := by
      rintro x ⟨s, t, hs, ht, hst, rfl⟩
      have hmem := hseg' ⟨s, t, hs, ht, hst, rfl⟩
      rw [hfr] at hmem
      rcases hmem with ⟨y, hy, hy_eq⟩
      have hcalc : s • (a + p) + t • (b + p) = (s • a + t • b) + p := by
        rw [smul_add, smul_add]
        have hp : s • p + t • p = p := by rw [← add_smul, hst, one_smul]
        calc s • a + s • p + (t • b + t • p) = (s • a + t • b) + (s • p + t • p) := by abel
          _ = (s • a + t • b) + p := by rw [hp]
      rw [hcalc] at hy_eq
      rwa [← add_right_cancel hy_eq]
    exact hw a ha b hb hne hseg (by simpa [add_sub_add_right_eq_sub] using hpar')

def coordSwap (j : Fin 3) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun x := WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))
  invFun x := WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Equiv.sum_comp (Equiv.swap j 2) (fun i => ‖x i‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))), norm_nonneg x]

lemma coordSwap_apply (j : Fin 3) (x : R3) (i : Fin 3) :
    coordSwap j x i = x (Equiv.swap j 2 i) := rfl

lemma coordSwap_involutive (j : Fin 3) (x : R3) :
    coordSwap j (coordSwap j x) = x := by ext i; simp [coordSwap_apply]

lemma isBody_image_isometry {K : Set R3} (hK : IsBody K) (Q : R3 ≃ₗᵢ[ℝ] R3) :
    IsBody (Q '' K) :=
  hK.linear_image Q.toContinuousLinearEquiv

lemma no_two_indep_symm_dirs_of_not_flat {K : Set R3} (hK : IsBody K)
    {u : S2} (hu_not_flat : u ∉ flatFaceGreatCircles K)
    {a b c : R3} (ha : a ∈ frontier K) (hb : b ∈ frontier K) (hne : a ≠ b)
    (hseg : segment ℝ a b ⊆ frontier K) {t : ℝ} (hpar : b - a = t • u.1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc_eq : c = (1 - lam) • a + lam • b) :
    NoTwoIndepSymmDirs K c := by
  intro w₁ w₂ hli hp₁ hm₁ hp₂ hm₂
  have hc_fr : c ∈ frontier K := hseg ⟨1 - lam, lam, by linarith, hlam0.le, by ring, hc_eq.symm⟩
  have hc_K : c ∈ K := (frontier_eq_diff_interior_of_isClosed hK.isCompact.isClosed ▸ hc_fr).1
  obtain ⟨n, hn_max⟩ := exists_supporting_normal_of_frontier hK hc_fr
  have hsup : suppFn K n.1 = inner ℝ n.1 c := suppFn_eq_of_max hc_K hn_max
  have hw₁_orth : inner ℝ n.1 w₁ = 0 := by
    have h1 := hn_max (c + w₁) hp₁; have h2 := hn_max (c - w₁) hm₁
    rw [inner_add_right] at h1; rw [inner_sub_right] at h2; linarith
  have hw₂_orth : inner ℝ n.1 w₂ = 0 := by
    have h1 := hn_max (c + w₂) hp₂; have h2 := hn_max (c - w₂) hm₂
    rw [inner_add_right] at h1; rw [inner_sub_right] at h2; linarith
  have hc_face : c ∈ exposedFace K n.1 := ⟨hc_K, hsup.symm⟩
  have hp₁_face : c + w₁ ∈ exposedFace K n.1 := ⟨hp₁,
    by rw [inner_add_right, hw₁_orth, add_zero, hsup]⟩
  have hp₂_face : c + w₂ ∈ exposedFace K n.1 := ⟨hp₂,
    by rw [inner_add_right, hw₂_orth, add_zero, hsup]⟩
  have haff : AffineIndependent ℝ ![c, c + w₁, c + w₂] := by
    intro s f hf_sum hf_comb
    let g : Fin 3 → ℝ := fun i => if i ∈ s then f i else 0
    have hg_sum : ∑ i : Fin 3, g i = 0 := by
      have : ∑ i : Fin 3, g i = ∑ i ∈ s, f i := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [g, hi])]
        exact Finset.sum_congr rfl (fun i hi => by simp [g, hi])
      rw [this, hf_sum]
    have hg_comb : ∑ i : Fin 3, g i • ![c, c + w₁, c + w₂] i = 0 := by
      have h1 := Finset.weightedVSub_eq_linear_combination s (p := ![c, c + w₁, c + w₂]) hf_sum
      rw [hf_comb] at h1
      have h2 : ∑ i : Fin 3, g i • ![c, c + w₁, c + w₂] i =
          ∑ i ∈ s, f i • ![c, c + w₁, c + w₂] i := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [g, hi])]
        exact Finset.sum_congr rfl (fun i hi => by simp [g, hi])
      rw [h2, ← h1]
    rw [Fin.sum_univ_three] at hg_sum hg_comb
    change g 0 • c + g 1 • (c + w₁) + g 2 • (c + w₂) = 0 at hg_comb
    have hw_comb : g 1 • w₁ + g 2 • w₂ = 0 := by
      have hrew : g 0 • c + g 1 • (c + w₁) + g 2 • (c + w₂) =
          (g 0 + g 1 + g 2) • c + g 1 • w₁ + g 2 • w₂ := by module
      rw [hrew, hg_sum, zero_smul, zero_add] at hg_comb; exact hg_comb
    have hli_app := Fintype.linearIndependent_iff.mp hli ![g 1, g 2] (by
      rw [Fin.sum_univ_two]; simpa using hw_comb)
    have hg1 : g 1 = 0 := hli_app 0
    have hg2 : g 2 = 0 := hli_app 1
    have hg0 : g 0 = 0 := by linarith
    intro i hi
    rw [← show g i = f i by simp [g, hi]]
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hn_flat : n ∈ flatFaceNormals K := ⟨c, c + w₁, c + w₂, hc_face, hp₁_face, hp₂_face, haff⟩
  have haK : a ∈ K := (frontier_eq_diff_interior_of_isClosed hK.isCompact.isClosed ▸ ha).1
  have hbK : b ∈ K := (frontier_eq_diff_interior_of_isClosed hK.isCompact.isClosed ▸ hb).1
  have ha_le : inner ℝ n.1 a ≤ inner ℝ n.1 c := hn_max a haK
  have hb_le : inner ℝ n.1 b ≤ inner ℝ n.1 c := hn_max b hbK
  have hcomb_inner : inner ℝ n.1 c = (1 - lam) * inner ℝ n.1 a + lam * inner ℝ n.1 b := by
    conv_lhs => rw [hc_eq]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ha_eq : inner ℝ n.1 a = inner ℝ n.1 c := by nlinarith
  have hb_eq : inner ℝ n.1 b = inner ℝ n.1 c := by nlinarith
  have hsub_zero : inner ℝ n.1 (b - a) = 0 := by rw [inner_sub_right, ha_eq, hb_eq, sub_self]
  rw [hpar, real_inner_smul_right] at hsub_zero
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_smul] at hpar
    exact hne (sub_eq_zero.mp hpar).symm
  exact hu_not_flat (mem_biUnion hn_flat ((mul_eq_zero.mp hsub_zero).resolve_left ht_ne))

lemma coordSwap_not_mem_flatFaceGreatCircles {K : Set R3} (j : Fin 3) {u : S2}
    (hu : u ∉ flatFaceGreatCircles K) :
    sphereMap (coordSwap j) u ∉ flatFaceGreatCircles (coordSwap j '' K) := by
  intro hmem
  rw [flatFaceGreatCircles, mem_iUnion₂] at hmem
  rcases hmem with ⟨n', ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, haff'⟩, hn'_orth⟩
  let Q := coordSwap j
  let n : S2 := sphereMap Q n'
  have hsup_eq : suppFn (Q '' K) n'.1 = suppFn K n.1 := by
    unfold suppFn; congr 1; ext r; simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx,
        by simpa [Q, n, sphereMap, coordSwap_involutive] using (Q.inner_map_map x (Q n'.1)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Q x, ⟨x, hx, rfl⟩,
        by simpa [Q, n, sphereMap, coordSwap_involutive] using Q.inner_map_map x (Q n'.1)⟩
  have hpull : ∀ y ∈ exposedFace (Q '' K) n'.1, Q y ∈ exposedFace K n.1 := by
    rintro y ⟨⟨x, hxK, rfl⟩, hval⟩
    refine ⟨by simpa [Q, coordSwap_involutive] using hxK, ?_⟩
    rw [← hsup_eq, ← hval]
    simpa [Q, n, sphereMap, coordSwap_involutive] using Q.inner_map_map n'.1 (Q x)
  have haff : AffineIndependent ℝ ![Q y₀, Q y₁, Q y₂] := by
    intro s f hf_sum hf_comb
    apply haff' s f hf_sum
    rw [Finset.weightedVSub_eq_linear_combination s hf_sum] at hf_comb ⊢
    apply Q.injective
    rw [map_sum, map_zero, ← hf_comb]
    exact Finset.sum_congr rfl fun i _ => by fin_cases i <;> simp [map_smul]
  have hn_flat : n ∈ flatFaceNormals K :=
    ⟨Q y₀, Q y₁, Q y₂, hpull y₀ hy₀, hpull y₁ hy₁, hpull y₂ hy₂, haff⟩
  have hu_orth : inner ℝ n.1 u.1 = 0 := by
    change inner ℝ (Q n'.1) u.1 = 0
    rw [← Q.inner_map_map (Q n'.1) u.1, coordSwap_involutive]
    exact hn'_orth
  exact hu (mem_biUnion hn_flat hu_orth)

theorem elr_segFreeSet_measurable_and_measure_one {K : Set R3} (hK : IsBody K) :
    MeasurableSet (segFreeSet K) ∧ σSphere (segFreeSet K)ᶜ = 0 ∧ σSphere (segFreeSet K) = 1 := by
  have hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4) :=
    fun u₀ δ hδ0 hδ2 => (σSphere_cap_eq u₀ hδ0 hδ2).le
  have hgc : ∀ n : R3, n ≠ 0 → σSphere {u : S2 | inner ℝ n u.1 = 0} = 0 :=
    fun _ hn => σSphere_greatCircle_eq_zero hn
  have hmeas : MeasurableSet (segFreeSet K) := segFreeSet_measurable hK
  rcases hK.interior_nonempty with ⟨p₀, hp₀⟩
  let K₀ : Set R3 := (fun x => x + (-p₀)) '' K
  have hK₀ : IsBody K₀ := hK.translate (-p₀)
  have h0K₀ : (0 : R3) ∈ interior K₀ := by
    let h : R3 ≃ₜ R3 := Homeomorph.addRight (-p₀)
    have hint : interior K₀ = (fun x => x + (-p₀)) '' interior K := by
      simpa [K₀, h] using (h.image_interior K).symm
    rw [hint]; exact ⟨p₀, hp₀, add_neg_cancel p₀⟩
  have hsf_eq : segFreeSet K₀ = segFreeSet K := segFreeSet_translate K (-p₀)
  have hcover : (segFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀ ⊆
      ⋃ (j : Fin 3) (m : ℕ) (q : ℚ),
        (sphereMap (coordSwap j)) ⁻¹' sliceDirSet (coordSwap j '' K₀) m (q : ℝ) := by
    rintro u ⟨hu_not_sf, hu_not_flat⟩
    simp only [mem_compl_iff, segFreeSet, mem_ofPred_eq, SegFree, not_forall,
      Classical.not_not] at hu_not_sf
    rcases hu_not_sf with ⟨a, ha, b, hb, hne, hseg, t, hpar⟩
    have hex_j : ∃ j : Fin 3, a j ≠ b j := by
      by_contra hall; push Not at hall; exact hne (by ext i; exact hall i)
    rcases hex_j with ⟨j, hj⟩
    let Q := coordSwap j
    let K' := Q '' K₀
    have hK' : IsBody K' := isBody_image_isometry hK₀ Q
    have hfr' : frontier K' = Q '' frontier K₀ := (Q.toHomeomorph.image_frontier K₀).symm
    have hu'_not_flat : sphereMap Q u ∉ flatFaceGreatCircles K' :=
      coordSwap_not_mem_flatFaceGreatCircles j hu_not_flat
    obtain ⟨a', b', ha', hb', hseg', t', hpar', hlt2⟩ :
        ∃ a' b' : R3, a' ∈ frontier K' ∧ b' ∈ frontier K' ∧
          segment ℝ a' b' ⊆ frontier K' ∧
          ∃ t' : ℝ, b' - a' = t' • (sphereMap Q u).1 ∧ a' 2 < b' 2 := by
      have hQa : Q a ∈ frontier K' := hfr' ▸ ⟨a, ha, rfl⟩
      have hQb : Q b ∈ frontier K' := hfr' ▸ ⟨b, hb, rfl⟩
      have hQseg : segment ℝ (Q a) (Q b) ⊆ frontier K' := by
        rintro y ⟨r, s, hr, hs, hrs, rfl⟩
        rw [hfr']; exact ⟨r • a + s • b, hseg ⟨r, s, hr, hs, hrs, rfl⟩, by simp [map_add, map_smul]⟩
      have hQpar : Q b - Q a = t • (sphereMap Q u).1 := by rw [← map_sub, hpar, map_smul]; rfl
      have hne2 : Q a 2 ≠ Q b 2 := by simpa [Q, coordSwap_apply] using hj
      rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · exact ⟨Q a, Q b, hQa, hQb, hQseg, t, hQpar, hlt⟩
      · exact ⟨Q b, Q a, hQb, hQa, segment_symm ℝ (Q a) (Q b) ▸ hQseg, -t,
          by rw [neg_smul, ← hQpar]; abel, hgt⟩
    have hne' : a' ≠ b' := fun h => ne_of_lt hlt2 (congrArg (fun x : R3 => x 2) h)
    have hdiff_pos : 0 < b' 2 - a' 2 := sub_pos.mpr hlt2
    obtain ⟨m, hm⟩ := exists_nat_gt (3 / (b' 2 - a' 2))
    let step : ℝ := 1 / ((m : ℝ) + 1)
    have hstep_pos : 0 < step := by positivity
    have h3step : 3 * step < b' 2 - a' 2 := by
      have h2 := (div_lt_iff₀ hdiff_pos).mp (by linarith : 3 / (b' 2 - a' 2) < (m : ℝ) + 1)
      dsimp only [step]
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; linarith
    obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (by linarith : a' 2 + step < b' 2 - step)
    rw [mem_iUnion]; refine ⟨j, ?_⟩
    rw [mem_iUnion]; refine ⟨m, ?_⟩
    rw [mem_iUnion]; refine ⟨q, ?_⟩
    change sphereMap Q u ∈ sliceDirSet K' m (q : ℝ)
    let lam : ℝ := ((q : ℝ) - a' 2) / (b' 2 - a' 2)
    have hlam0 : 0 < lam := div_pos (by linarith) hdiff_pos
    have hlam1 : lam < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
    let c : R3 := (1 - lam) • a' + lam • b'
    have hc_2 : c 2 = (q : ℝ) := by
      simp only [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]; field_simp; ring
    let c' : R2 := proj2 c
    have hc'_eq : embed3 (q : ℝ) c' = c := by rw [← hc_2]; exact embed3_proj2 c
    let v : R2 := (b' 2 - a' 2)⁻¹ • (proj2 b' - proj2 a')
    have hv_embed : (b' 2 - a' 2) • embed3 1 v = b' - a' := by
      ext i; fin_cases i
      · simp [embed3, v, proj2, mul_inv_cancel_left₀ hdiff_pos.ne']
      · simp [embed3, v, proj2, mul_inv_cancel_left₀ hdiff_pos.ne']
      · simp [embed3]
    have hc_fr : embed3 (q : ℝ) c' ∈ frontier K' := by
      rw [hc'_eq]; exact hseg' ⟨1 - lam, lam, by linarith, hlam0.le, by ring, rfl⟩
    have hc_no2 : NoTwoIndepSymmDirs K' (embed3 (q : ℝ) c') := by
      rw [hc'_eq]
      exact no_two_indep_symm_dirs_of_not_flat hK' hu'_not_flat ha' hb' hne'
        hseg' hpar' hlam0 hlam1 rfl
    have hc_plus_K : embed3 (q : ℝ) c' + step • embed3 1 v ∈ K' := by
      let μ : ℝ := ((q : ℝ) + step - a' 2) / (b' 2 - a' 2)
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hdiff_pos.le
      have hμ1 : μ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      have heq : embed3 (q : ℝ) c' + step • embed3 1 v = (1 - μ) • a' + μ • b' := by
        rw [hc'_eq, show step • embed3 1 v = (step / (b' 2 - a' 2)) • (b' - a') by
          rw [← hv_embed, smul_smul, div_mul_cancel₀ _ hdiff_pos.ne'],
          show μ = lam + step / (b' 2 - a' 2) by dsimp [μ, lam]; field_simp; ring]
        dsimp only [c]; module
      rw [heq]
      exact (frontier_eq_diff_interior_of_isClosed hK'.isCompact.isClosed ▸
        hseg' ⟨1 - μ, μ, by linarith, hμ0, by ring, rfl⟩).1
    have hc_minus_K : embed3 (q : ℝ) c' - step • embed3 1 v ∈ K' := by
      let μ : ℝ := ((q : ℝ) - step - a' 2) / (b' 2 - a' 2)
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hdiff_pos.le
      have hμ1 : μ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      have heq : embed3 (q : ℝ) c' - step • embed3 1 v = (1 - μ) • a' + μ • b' := by
        rw [hc'_eq, show step • embed3 1 v = (step / (b' 2 - a' 2)) • (b' - a') by
          rw [← hv_embed, smul_smul, div_mul_cancel₀ _ hdiff_pos.ne'],
          show μ = lam - step / (b' 2 - a' 2) by dsimp [μ, lam]; field_simp; ring]
        dsimp only [c]; module
      rw [heq]
      exact (frontier_eq_diff_interior_of_isClosed hK'.isCompact.isClosed ▸
        hseg' ⟨1 - μ, μ, by linarith, hμ0, by ring, rfl⟩).1
    have hu'_eq : sphereMap Q u = slopeMap v ∨ (sphereMap Q u).1 = -(slopeMap v).1 := by
      have heq : t' • (sphereMap Q u).1 = (b' 2 - a' 2) • embed3 1 v :=
        hpar'.symm.trans hv_embed.symm
      have ht'_ne : t' ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hpar'
        exact hne' (sub_eq_zero.mp hpar').symm
      have hu'_norm : ‖(sphereMap Q u).1‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereMap Q u).2
      have hnorm_eq : |t'| = (b' 2 - a' 2) * ‖embed3 1 v‖ := by
        have := congrArg norm heq
        simpa [norm_smul, Real.norm_eq_abs, hu'_norm, mul_one, abs_of_pos hdiff_pos] using this
      have hne_v : ‖embed3 1 v‖ ≠ 0 := (lt_of_lt_of_le zero_lt_one (norm_embed3_one_ge_one v)).ne'
      rcases lt_or_gt_of_ne ht'_ne with ht'_neg | ht'_pos
      · right
        have ht'_val : t' = -((b' 2 - a' 2) * ‖embed3 1 v‖) := by
          rw [abs_of_neg ht'_neg] at hnorm_eq; linarith
        have hu1 : (sphereMap Q u).1 = t'⁻¹ • ((b' 2 - a' 2) • embed3 1 v) := by
          rw [← heq, inv_smul_smul₀ ht'_ne]
        rw [hu1, ht'_val, smul_smul, show (-((b' 2 - a' 2) * ‖embed3 1 v‖))⁻¹ * (b' 2 - a' 2) =
          -(‖embed3 1 v‖⁻¹) by have := hdiff_pos.ne'; field_simp, neg_smul]
        rfl
      · left
        apply Subtype.ext
        have ht'_val : t' = (b' 2 - a' 2) * ‖embed3 1 v‖ := by
          rw [abs_of_pos ht'_pos] at hnorm_eq; exact hnorm_eq
        have hu1 : (sphereMap Q u).1 = t'⁻¹ • ((b' 2 - a' 2) • embed3 1 v) := by
          rw [← heq, inv_smul_smul₀ ht'_ne]
        rw [hu1, ht'_val, smul_smul, show ((b' 2 - a' 2) * ‖embed3 1 v‖)⁻¹ * (b' 2 - a' 2) =
          ‖embed3 1 v‖⁻¹ by have := hdiff_pos.ne'; field_simp]
        rfl
    exact ⟨c', v, hc_fr, hc_no2, hc_plus_K, hc_minus_K, hu'_eq⟩
  have hunion_zero : σSphere (⋃ (j : Fin 3) (m : ℕ) (q : ℚ),
      (sphereMap (coordSwap j)) ⁻¹' sliceDirSet (coordSwap j '' K₀) m (q : ℝ)) = 0 := by
    refine measure_iUnion_null fun j => measure_iUnion_null fun m => measure_iUnion_null fun q => ?_
    rw [σSphere_preimage_sphereMap (coordSwap j)]
    exact sliceDirSet_measure_zero hcap (isBody_image_isometry hK₀ (coordSwap j)) m (q : ℝ)
  have hdiff_zero : σSphere ((segFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀) = 0 :=
    measure_mono_null hcover hunion_zero
  have hflat_zero : σSphere (flatFaceGreatCircles K₀) = 0 :=
    (flat_faces_countable_measure_zero_of_gc hgc hK₀ h0K₀).2
  have hcompl_zero : σSphere (segFreeSet K)ᶜ = 0 := by
    rw [← hsf_eq]
    have hsub : (segFreeSet K₀)ᶜ ⊆
        ((segFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀) ∪ flatFaceGreatCircles K₀ := by
      intro u hu
      by_cases h : u ∈ flatFaceGreatCircles K₀
      · exact Or.inr h
      · exact Or.inl ⟨hu, h⟩
    have hle : σSphere (segFreeSet K₀)ᶜ ≤
        σSphere ((segFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀) + σSphere (flatFaceGreatCircles K₀) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hdiff_zero, hflat_zero, add_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  refine ⟨hmeas, hcompl_zero, ?_⟩
  have h1 := measure_compl hmeas (measure_ne_top σSphere (segFreeSet K))
  rw [measure_univ, hcompl_zero] at h1
  have h2 := congrArg (· + σSphere (segFreeSet K)) h1
  have hle1 : σSphere (segFreeSet K) ≤ 1 := by
    calc σSphere (segFreeSet K) ≤ σSphere Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  rw [zero_add, tsub_add_cancel_of_le hle1] at h2
  exact h2

end
end Hadwiger3D.SegmentFreeAux

end

/- Section2 Prelims -/
section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal Pointwise

namespace Hadwiger3D

noncomputable section

theorem σSphere_cap_pos (u₀ : S2) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} = ENNReal.ofReal (δ ^ 2 / 4) ∧
    0 < δ ^ 2 / 4 :=
  ⟨σSphere_cap_eq u₀ hδ0.le hδ2, by positivity⟩

theorem lemma_fatou_sphere {f : ℕ → S2 → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    ∫⁻ ξ : S2, Filter.liminf (fun k => f k ξ) atTop ∂σSphere ≤
      Filter.liminf (fun k => ∫⁻ ξ : S2, f k ξ ∂σSphere) atTop :=
  MeasureTheory.lintegral_liminf_le hf

theorem lemma_fatou_sphere_real {f : ℕ → S2 → ℝ}
    (hf_meas : ∀ k, Measurable (f k))
    (hf_nonneg : ∀ k ξ, 0 ≤ f k ξ)
    (hf_int : ∀ k, Integrable (f k) σSphere) :
    ∫⁻ ξ : S2, Filter.liminf (fun k => ENNReal.ofReal (f k ξ)) atTop ∂σSphere ≤
      Filter.liminf (fun k => ENNReal.ofReal (∫ ξ : S2, f k ξ ∂σSphere)) atTop := by
  have h1 := lemma_fatou_sphere (fun k => (hf_meas k).ennreal_ofReal)
  have h2 : (fun k => ∫⁻ ξ : S2, ENNReal.ofReal (f k ξ) ∂σSphere) =
      fun k => ENNReal.ofReal (∫ ξ : S2, f k ξ ∂σSphere) := by
    funext k
    exact (ofReal_integral_eq_lintegral_ofReal (hf_int k)
      (Eventually.of_forall (hf_nonneg k))).symm
  rwa [h2] at h1

def IsConvexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

lemma IsConvexBody.isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : IsCompact C := hC.1

lemma IsConvexBody.convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : Convex ℝ C := hC.2.1

lemma IsConvexBody.interior_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : (interior C).Nonempty := hC.2.2

lemma IsConvexBody.isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : IsClosed C := hC.1.isClosed

lemma IsConvexBody.isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : Bornology.IsBounded C := hC.1.isBounded

lemma IsConvexBody.nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : C.Nonempty := hC.2.2.mono interior_subset

lemma IsConvexBody.convex_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : Convex ℝ (interior C) := hC.2.1.interior

theorem convex_interior_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {p x : E}
    (hp : p ∈ interior C) (hx : x ∈ closure C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  hC.combo_closure_interior_mem_interior hx hp (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

theorem convex_interior_segment_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {p x : E}
    (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  convex_interior_segment hC hp (subset_closure hx) ht0 ht1

theorem convexBody_closure_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : closure (interior C) = C := by
  rw [hC.convex.closure_interior_eq_closure_of_nonempty_interior hC.interior_nonempty,
    hC.isClosed.closure_eq]

theorem convexBody_frontier_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : frontier C = C \ interior C := by
  rw [frontier, hC.isClosed.closure_eq]

theorem convexBody_frontier_compact_nonempty {C : Set R3} (hC : IsConvexBody C) :
    IsCompact (frontier C) ∧ (frontier C).Nonempty := by
  refine ⟨hC.isCompact.of_isClosed_subset isClosed_frontier
    (by rw [convexBody_frontier_eq hC]; exact sdiff_subset), ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hopen : IsOpen C := by
    have hsub : C ⊆ interior C := fun x hx => by
      by_contra hnot
      have : x ∈ frontier C := by rw [convexBody_frontier_eq hC]; exact ⟨hx, hnot⟩
      rw [hne] at this; exact this
    exact interior_eq_iff_isOpen.mp (subset_antisymm interior_subset hsub)
  rcases isClopen_iff.mp ⟨hC.isClosed, hopen⟩ with hCempty | hCuniv
  · exact hC.nonempty.ne_empty hCempty
  · obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : R3)
    let e0 : R3 := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let y : R3 := (|R| + 1) • e0
    have hy : y ∈ C := by rw [hCuniv]; trivial
    have hle : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    have hy_norm : ‖y‖ = |R| + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0, mul_one]
    linarith [le_abs_self R]

theorem IsConvexBody.affine_image {K : Set R3} (hK : IsConvexBody K)
    (M : R3 ≃L[ℝ] R3) (b : R3) :
    IsConvexBody ((fun x => M x + b) '' K) := by
  let f : R3 ≃ₜ R3 := M.toHomeomorph.trans (Homeomorph.addRight b)
  have hf_eq : (fun x => M x + b) = f := rfl
  refine ⟨hK.isCompact.image f.continuous, ?_, ?_⟩
  · have hlin : Convex ℝ (M '' K) := hK.convex.linear_image M.toLinearMap
    simpa [Set.image_image, Function.comp, add_comm] using hlin.translate b
  · rw [hf_eq, ← f.image_interior]
    exact hK.interior_nonempty.image f

theorem IsConvexBody.linear_image {K : Set R3} (hK : IsConvexBody K) (M : R3 ≃L[ℝ] R3) :
    IsConvexBody (M '' K) := by
  simpa using hK.affine_image M 0

theorem IsConvexBody.translate {K : Set R3} (hK : IsConvexBody K) (b : R3) :
    IsConvexBody ((fun x => x + b) '' K) := by
  simpa using hK.affine_image (ContinuousLinearEquiv.refl ℝ R3) b

def posHomothet (K : Set R3) (lam : ℝ) (v : R3) : Set R3 :=
  (fun x => lam • x + v) '' K

def IsSmallerPosHomothet (K S : Set R3) : Prop :=
  ∃ (lam : ℝ) (v : R3), 0 < lam ∧ lam < 1 ∧ S = posHomothet K lam v

def CoveredByHomothets (K : Set R3) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ (lam : Fin m → ℝ) (v : Fin m → R3),
    (∀ i : Fin m, 0 < lam i ∧ lam i < 1) ∧
    K ⊆ ⋃ i : Fin m, posHomothet K (lam i) (v i)

def coveringNumber (K : Set R3) : ℕ :=
  sInf {m : ℕ | CoveredByHomothets K m}

theorem exists_coveredByHomothets {K : Set R3} (hK : IsConvexBody K) :
    ∃ m : ℕ, CoveredByHomothets K m := by
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  let U : R3 → Set R3 := fun c => Metric.ball c (r / 2)
  have hcover : K ⊆ ⋃ c ∈ K, U c := fun x hx =>
    mem_biUnion hx (Metric.mem_ball_self (half_pos hr))
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ :=
    hK.isCompact.elim_finite_subcover_image (fun c _ => Metric.isOpen_ball) hcover
  classical
  let s : Finset R3 := hF_fin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty
    have hx_mem := hF_cov hx₀
    rw [mem_iUnion₂] at hx_mem
    obtain ⟨c, hcF, _⟩ := hx_mem
    exact ⟨c, hF_fin.mem_toFinset.mpr hcF⟩
  let m : ℕ := Fintype.card s
  have hm : 1 ≤ m := by
    dsimp only [m]
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hs_ne
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  refine ⟨m, hm, fun _ => 1 / 2, fun i => (e i).1 - (1 / 2 : ℝ) • p₀,
    fun _ => ⟨by norm_num, by norm_num⟩, ?_⟩
  intro x hxK
  have hx_mem := hF_cov hxK
  rw [mem_iUnion₂] at hx_mem
  obtain ⟨c, hcF, hxc⟩ := hx_mem
  let idx : Fin m := e.symm ⟨c, hF_fin.mem_toFinset.mpr hcF⟩
  have hce : (e idx).1 = c := by simp [idx]
  rw [mem_iUnion]
  refine ⟨idx, p₀ + (2 : ℝ) • (x - c), ?_, ?_⟩
  · apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : p₀ + (2 : ℝ) • (x - c) - p₀ = (2 : ℝ) • (x - c) := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    rw [Metric.mem_ball, dist_eq_norm] at hxc
    linarith
  · dsimp only
    rw [hce]
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

theorem coveringNumber_spec {K : Set R3} (hK : IsConvexBody K) :
    CoveredByHomothets K (coveringNumber K) ∧
    (∀ m : ℕ, CoveredByHomothets K m → coveringNumber K ≤ m) :=
  ⟨Nat.sInf_mem (s := {m | CoveredByHomothets K m}) (exists_coveredByHomothets hK),
    fun _ hm => Nat.sInf_le (s := {m | CoveredByHomothets K m}) hm⟩

theorem coveringNumber_eq_iff {K : Set R3} (hK : IsConvexBody K) {n : ℕ} :
    coveringNumber K = n ↔
      CoveredByHomothets K n ∧ ∀ m : ℕ, m < n → ¬ CoveredByHomothets K m := by
  obtain ⟨hmem, hmin⟩ := coveringNumber_spec hK
  constructor
  · rintro rfl
    exact ⟨hmem, fun m hm hc => not_le_of_gt hm (hmin m hc)⟩
  · rintro ⟨hn, hlt⟩
    apply le_antisymm (hmin n hn)
    by_contra hgt
    push Not at hgt
    exact hlt (coveringNumber K) hgt hmem

def unitCube : Set R3 :=
  {x : R3 | ∀ i : Fin 3, |x i| ≤ 1}

def IsAffineCube (K : Set R3) : Prop :=
  ∃ (M : R3 ≃L[ℝ] R3) (b : R3), K = (fun x => M x + b) '' unitCube

lemma unitCube_eq_pi :
    unitCube = (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp only [unitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
  rfl

lemma isCompact_unitCube : IsCompact unitCube := by
  rw [unitCube_eq_pi]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

lemma convex_unitCube : Convex ℝ unitCube := by
  intro x hx y hy a b ha hb hab i
  calc |(a • x + b • y) i|
      = |a * x i + b * y i| := rfl
    _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr; exacts [hx i, hy i]
    _ = 1 := by linarith

lemma closedBall_subset_unitCube : unitBall ⊆ unitCube := by
  intro x hx i
  rw [unitBall, Metric.mem_closedBall, dist_zero_right] at hx
  exact (PiLp.norm_apply_le x i).trans hx

lemma isConvexBody_unitCube : IsConvexBody unitCube := by
  refine ⟨isCompact_unitCube, convex_unitCube, 0, ?_⟩
  exact mem_interior.mpr ⟨Metric.ball 0 1,
    Metric.ball_subset_closedBall.trans closedBall_subset_unitCube,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩

def IlluminatesPoint (K : Set R3) (u x : R3) : Prop :=
  u ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K

def IlluminatesBoundary {m : ℕ} (K : Set R3) (u : Fin m → R3) : Prop :=
  (∀ i : Fin m, u i ≠ 0) ∧ ∀ x ∈ frontier K, ∃ i : Fin m, IlluminatesPoint K (u i) x

def supportFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (u : E) : ℝ :=
  sSup ((fun x : E => inner ℝ x u) '' C)

def widthDir (C : Set R3) (u : R3) : ℝ :=
  supportFn C u + supportFn C (-u)

def meanWidth (C : Set R3) : ℝ :=
  ∫ u : S2, (supportFn C u.1 + supportFn C (-u.1)) ∂σSphere

lemma supportFn_bddAbove {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (u : E) :
    BddAbove ((fun x : E => inner ℝ x u) '' C) :=
  (hC.image (continuous_id.inner (𝕜 := ℝ) continuous_const)).bddAbove

theorem exists_mem_supportFn_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty) (u : E) :
    ∃ x ∈ C, inner ℝ x u = supportFn C u := by
  obtain ⟨x, hxC, hxmax⟩ :=
    hC.exists_isMaxOn hCne (continuous_id.inner (𝕜 := ℝ) continuous_const).continuousOn
  refine ⟨x, hxC, le_antisymm ?_ ?_⟩
  · exact le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hxC)
  · refine csSup_le (hCne.image _) ?_
    rintro _ ⟨y, hyC, rfl⟩
    exact hxmax hyC

theorem inner_le_supportFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x ∈ C) (u : E) :
    inner ℝ x u ≤ supportFn C u :=
  le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hx)

theorem supportFn_le_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty) (u : E) (c : ℝ) :
    supportFn C u ≤ c ↔ ∀ x ∈ C, inner ℝ x u ≤ c := by
  constructor
  · intro h x hx
    exact (inner_le_supportFn hC hx u).trans h
  · intro h
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

theorem supportFn_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C₁ C₂ : Set E} (hC₁ne : C₁.Nonempty) (hC₂ : IsCompact C₂)
    (hsub : C₁ ⊆ C₂) (u : E) :
    supportFn C₁ u ≤ supportFn C₂ u := by
  refine csSup_le (hC₁ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact inner_le_supportFn hC₂ (hsub hx) u

theorem supportFn_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hCne : C.Nonempty) :
    supportFn C 0 = 0 := by
  unfold supportFn
  have hImg : (fun x : E => inner ℝ x (0 : E)) '' C = {0} := by
    ext r
    simp only [mem_image, inner_zero_right, mem_singleton_iff]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl,
      fun h => by subst h; rcases hCne with ⟨x, hx⟩; exact ⟨x, hx, rfl⟩⟩
  rw [hImg, csSup_singleton]

theorem supportFn_smul_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (u : E) :
    supportFn C (α • u) = α * supportFn C u := by
  apply le_antisymm
  · rw [supportFn_le_iff hC hCne]
    intro x hx
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hC hx u) hα
  · obtain ⟨x, hx, hxu⟩ := exists_mem_supportFn_eq hC hCne u
    have hle := inner_le_supportFn hC hx (α • u)
    rw [inner_smul_right, hxu] at hle
    exact hle

theorem supportFn_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty) (u v : E) :
    supportFn C (u + v) ≤ supportFn C u + supportFn C v := by
  rw [supportFn_le_iff hC hCne]
  intro x hx
  rw [inner_add_right]
  exact add_le_add (inner_le_supportFn hC hx u) (inner_le_supportFn hC hx v)

theorem supportFn_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty) :
    Continuous (supportFn C) := by
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hbound : ∀ x ∈ C, ‖x‖ ≤ R := fun x hx =>
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx : ‖x‖ ≤ R₀).trans
      (le_max_left R₀ 0)
  let R_nn : ℝ≥0 := ⟨R, hR_nonneg⟩
  have hlip : LipschitzWith R_nn (supportFn C) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |supportFn C u - supportFn C v| ≤ R * ‖u - v‖
    have hstep : ∀ a b : E, supportFn C a - supportFn C b ≤ R * ‖a - b‖ := by
      intro a b
      obtain ⟨x, hxC, hxa⟩ := exists_mem_supportFn_eq hC hCne a
      have hxb : inner ℝ x b ≤ supportFn C b := inner_le_supportFn hC hxC b
      calc supportFn C a - supportFn C b
          ≤ inner ℝ x a - inner ℝ x b := by linarith
        _ = inner ℝ x (a - b) := by rw [inner_sub_right]
        _ ≤ ‖x‖ * ‖a - b‖ := real_inner_le_norm x (a - b)
        _ ≤ R * ‖a - b‖ := mul_le_mul_of_nonneg_right (hbound x hxC) (norm_nonneg _)
    rw [abs_le]
    refine ⟨?_, hstep u v⟩
    have := hstep v u
    rw [norm_sub_rev] at this
    linarith
  exact hlip.continuous

theorem meanWidth_eq_two_expect_supportFn {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) :
    meanWidth C = 2 * ∫ u : S2, supportFn C u.1 ∂σSphere := by
  have instS2 : CompactSpace S2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hcont_pos : Continuous (fun u : S2 => supportFn C u.1) :=
    (supportFn_continuous hC hCne).comp continuous_subtype_val
  have hcont_neg : Continuous (fun u : S2 => supportFn C (-u.1)) :=
    (supportFn_continuous hC hCne).comp continuous_subtype_val.neg
  have hint_pos : Integrable (fun u : S2 => supportFn C u.1) σSphere :=
    hcont_pos.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_neg : Integrable (fun u : S2 => supportFn C (-u.1)) σSphere :=
    hcont_neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold meanWidth
  rw [integral_add hint_pos hint_neg]
  have hneg_eq : ∫ u : S2, supportFn C (-u.1) ∂σSphere = ∫ u : S2, supportFn C u.1 ∂σSphere :=
    integral_comp_sphereMap (LinearIsometryEquiv.neg ℝ (E := R3)) (fun u : S2 => supportFn C u.1)
  rw [hneg_eq, two_mul]

abbrev minkowskiGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (x : E) : ℝ :=
  gauge C x

abbrev minkowskiNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (x : E) : ℝ :=
  gauge C x

lemma minkowskiGauge_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (x : E) :
    minkowskiGauge C x = sInf {t : ℝ | 0 < t ∧ x ∈ t • C} := rfl

theorem convexBody_exists_balls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ Metric.closedBall (0 : E) r ⊆ C ∧
      C ⊆ Metric.closedBall (0 : E) R := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : E)
  let r : ℝ := r₀ / 2
  let R : ℝ := max r R₀
  have hr : 0 < r := half_pos hr₀
  refine ⟨r, R, hr, le_max_left r R₀, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  · exact hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right r R₀))

lemma convexBody_absorbent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (h0 : (0 : E) ∈ interior C) : Absorbent ℝ C :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)

theorem gauge_bounds_of_closedBalls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hball : Metric.closedBall (0 : E) r ⊆ C) (hclosed : C ⊆ Metric.closedBall (0 : E) R) (x : E) :
    (1 / R) * ‖x‖ ≤ gauge C x ∧ gauge C x ≤ (1 / r) * ‖x‖ := by
  have hR : 0 < R := hr.trans_le hrR
  have hopen : Metric.ball (0 : E) r ⊆ C := Metric.ball_subset_closedBall.trans hball
  refine ⟨?_, ?_⟩
  · simpa [one_div, div_eq_inv_mul] using
      le_gauge_of_subset_closedBall ((absorbent_ball_zero hr).mono hopen) hR.le hclosed
  · have h := mul_gauge_le_norm (x := x) hopen
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
    exact h

theorem convexBody_gauge_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x y : E) :
    gauge C (x + y) ≤ gauge C x + gauge C y :=
  gauge_add_le hC.convex (convexBody_absorbent h0) x y

theorem convexBody_gauge_smul_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) {α : ℝ} (hα : 0 ≤ α) (x : E) :
    gauge C (α • x) = α * gauge C x := by
  simpa [smul_eq_mul] using gauge_smul_of_nonneg (s := C) hα x

theorem convexBody_gauge_lipschitz_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ C) (x y : E) :
    |gauge C x - gauge C y| ≤ (1 / r) * ‖x - y‖ := by
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : (0 : ℝ≥0) < r' := hr
  have hlip : LipschitzWith r'⁻¹ (gauge C) :=
    hC.convex.lipschitzWith_gauge hr' (Metric.ball_subset_closedBall.trans hball)
  have hdist := hlip.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_inv] at hdist
  change |gauge C x - gauge C y| ≤ r⁻¹ * ‖x - y‖ at hdist
  simpa [one_div] using hdist

theorem convexBody_gauge_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) :
    Continuous (gauge C) :=
  continuous_gauge hC.convex (mem_interior_iff_mem_nhds.mp h0)

theorem mem_iff_gauge_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x : E) :
    x ∈ C ↔ gauge C x ≤ 1 := by
  have h := gauge_le_one_iff_mem_closure hC.convex (mem_interior_iff_mem_nhds.mp h0) (x := x)
  rw [hC.isClosed.closure_eq] at h
  exact h.symm

theorem mem_smul_iff_gauge_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C)
    {lam : ℝ} (hlam : 0 < lam) (x : E) :
    x ∈ lam • C ↔ gauge C x ≤ lam := by
  constructor
  · rintro ⟨y, hyC, rfl⟩
    rw [convexBody_gauge_smul_of_nonneg C hlam.le]
    have hy : gauge C y ≤ 1 := (mem_iff_gauge_le_one hC h0 y).mp hyC
    nlinarith
  · intro hle
    have hscaled : gauge C (lam⁻¹ • x) ≤ 1 := by
      rw [convexBody_gauge_smul_of_nonneg C (inv_nonneg.mpr hlam.le)]
      exact (inv_mul_le_iff₀' hlam).mpr (by simpa [mul_comm] using hle)
    refine ⟨lam⁻¹ • x, (mem_iff_gauge_le_one hC h0 _).mpr hscaled, ?_⟩
    exact smul_inv_smul₀ hlam.ne' x

theorem mem_interior_iff_gauge_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x : E) :
    x ∈ interior C ↔ gauge C x < 1 :=
  (gauge_lt_one_iff_mem_interior hC.convex (mem_interior_iff_mem_nhds.mp h0)).symm

theorem mem_frontier_iff_gauge_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x : E) :
    x ∈ frontier C ↔ gauge C x = 1 :=
  (gauge_eq_one_iff_mem_frontier hC.convex (mem_interior_iff_mem_nhds.mp h0)).symm

theorem gauge_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) {x : E} (hx : x ≠ 0) :
    0 < gauge C x := by
  obtain ⟨r, R, hr, hrR, hball, hclosed⟩ := convexBody_exists_balls hC h0
  have hR : 0 < R := hr.trans_le hrR
  have hlb := (gauge_bounds_of_closedBalls hr hrR hball hclosed x).1
  exact lt_of_lt_of_le (mul_pos (one_div_pos.mpr hR) (norm_pos_iff.mpr hx)) hlb

theorem gauge_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x : E) :
    gauge C x = 0 ↔ x = 0 := by
  refine ⟨fun h => by by_contra hx; exact (gauge_pos_of_ne_zero hC h0 hx).ne' h, ?_⟩
  rintro rfl; exact gauge_zero

theorem gauge_neg_of_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (x : E) :
    gauge C (-x) = gauge C x :=
  gauge_neg (fun y hy => (hsymm y).mp hy) x

theorem gauge_sub_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (x y : E) :
    gauge C (x - y) = gauge C (y - x) := by
  rw [← neg_sub y x, gauge_neg_of_symm hsymm]

theorem gauge_smul_abs_of_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (a : ℝ) (x : E) :
    gauge C (a • x) = |a| * gauge C x := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha, convexBody_gauge_smul_of_nonneg C ha x]
  · have hneg : 0 ≤ -a := by linarith
    have heq : a • x = -((-a) • x) := by simp
    rw [heq, gauge_neg_of_symm hsymm, convexBody_gauge_smul_of_nonneg C hneg x, abs_of_neg ha]

theorem lemma_gauge_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hball : Metric.closedBall (0 : E) r ⊆ C) (hclosed : C ⊆ Metric.closedBall (0 : E) R) :
    (∀ x : E, (1 / R) * ‖x‖ ≤ minkowskiGauge C x ∧ minkowskiGauge C x ≤ (1 / r) * ‖x‖) ∧
    (∀ (α : ℝ) (x : E), 0 ≤ α → minkowskiGauge C (α • x) = α * minkowskiGauge C x) ∧
    (∀ x y : E, minkowskiGauge C (x + y) ≤ minkowskiGauge C x + minkowskiGauge C y) ∧
    (∀ x y : E, |minkowskiGauge C x - minkowskiGauge C y| ≤ (1 / r) * ‖x - y‖) ∧
    (∀ (lam : ℝ) (x : E), 0 < lam → (x ∈ lam • C ↔ minkowskiGauge C x ≤ lam)) ∧
    (∀ x : E, x ∈ interior C ↔ minkowskiGauge C x < 1) ∧
    ((∀ x : E, x ∈ C ↔ -x ∈ C) →
      (∀ x : E, minkowskiNorm C x = 0 ↔ x = 0) ∧
      (∀ (a : ℝ) (x : E), minkowskiNorm C (a • x) = |a| * minkowskiNorm C x) ∧
      (∀ x y : E, minkowskiNorm C (x + y) ≤ minkowskiNorm C x + minkowskiNorm C y)) :=
  ⟨gauge_bounds_of_closedBalls hr hrR hball hclosed,
   fun _ x hα => convexBody_gauge_smul_of_nonneg C hα x,
   convexBody_gauge_add_le hC h0,
   convexBody_gauge_lipschitz_closedBall hC hr hball,
   fun _ x hlam => mem_smul_iff_gauge_le hC h0 hlam x,
   mem_interior_iff_gauge_lt_one hC h0,
   fun hsymm =>
     ⟨gauge_eq_zero_iff hC h0,
      gauge_smul_abs_of_symm hsymm,
      convexBody_gauge_add_le hC h0⟩⟩

def centralSymmetral (K : Set R3) : Set R3 :=
  {z : R3 | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)}

lemma centralSymmetral_eq_image (K : Set R3) :
    centralSymmetral K = (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K) := by
  ext z
  simp only [centralSymmetral, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
  exact ⟨fun ⟨x, hx, y, hy, hz⟩ => ⟨x, y, ⟨hx, hy⟩, hz.symm⟩,
    fun ⟨x, y, ⟨hx, hy⟩, hz⟩ => ⟨x, hx, y, hy, hz.symm⟩⟩

theorem centralSymmetral_symm (K : Set R3) (z : R3) :
    z ∈ centralSymmetral K ↔ -z ∈ centralSymmetral K := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, by rw [← smul_neg, neg_sub]⟩
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨y, hy, x, hx, ?_⟩
    have h' : z = -((1 / 2 : ℝ) • (x - y)) := by
      have := congrArg Neg.neg h
      simpa using this
    rw [h', ← smul_neg, neg_sub]

theorem neg_centralSymmetral (K : Set R3) :
    -centralSymmetral K = centralSymmetral K := by
  ext z
  simp only [Set.mem_neg]
  exact (centralSymmetral_symm K z).symm

theorem zero_mem_interior_centralSymmetral {K : Set R3} (hK : IsConvexBody K) :
    (0 : R3) ∈ interior (centralSymmetral K) := by
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  have hsub : Metric.ball (0 : R3) r ⊆ centralSymmetral K := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hplus : p₀ + z ∈ K := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hminus : p₀ - z ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz)
    refine ⟨p₀ + z, hplus, p₀ - z, hminus, ?_⟩
    have hdiff : (p₀ + z) - (p₀ - z) = (2 : ℝ) • z := by rw [two_smul]; abel
    rw [hdiff, smul_smul]; norm_num
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hsub)

theorem centralSymmetral_isConvexBody {K : Set R3} (hK : IsConvexBody K) :
    IsConvexBody (centralSymmetral K) := by
  let L : R3 × R3 →ₗ[ℝ] R3 :=
    { toFun := fun p => (1 / 2 : ℝ) • (p.1 - p.2)
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_sub_add_comm, smul_add]
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, ← smul_sub, smul_comm c, RingHom.id_apply] }
  have himg : centralSymmetral K = L '' (K ×ˢ K) := centralSymmetral_eq_image K
  have hcont : Continuous (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) :=
    ((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
      (continuous_fst.sub continuous_snd)
  refine ⟨?_, ?_, ⟨0, zero_mem_interior_centralSymmetral hK⟩⟩
  · rw [centralSymmetral_eq_image]; exact (hK.isCompact.prod hK.isCompact).image hcont
  · rw [himg]; exact (hK.convex.prod hK.convex).linear_image L

theorem supportFn_centralSymmetral {K : Set R3} (hK : IsCompact K) (hKne : K.Nonempty) (u : R3) :
    supportFn (centralSymmetral K) u = (supportFn K u + supportFn K (-u)) / 2 := by
  have hS_compact : IsCompact (centralSymmetral K) := by
    rw [centralSymmetral_eq_image]
    exact (hK.prod hK).image
      (((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
        (continuous_fst.sub continuous_snd))
  have hSne : (centralSymmetral K).Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    exact ⟨0, x, hx, x, hx, by simp⟩
  apply le_antisymm
  · rw [supportFn_le_iff hS_compact hSne]
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left]
    have hx' : inner ℝ x u ≤ supportFn K u := inner_le_supportFn hK hx u
    have hy' : -inner ℝ y u ≤ supportFn K (-u) := by
      rw [← inner_neg_right]; exact inner_le_supportFn hK hy (-u)
    linarith
  · obtain ⟨x, hx, hxu⟩ := exists_mem_supportFn_eq hK hKne u
    obtain ⟨y, hy, hyu⟩ := exists_mem_supportFn_eq hK hKne (-u)
    have hz : (1 / 2 : ℝ) • (x - y) ∈ centralSymmetral K := ⟨x, hx, y, hy, rfl⟩
    have hle := inner_le_supportFn hS_compact hz u
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left] at hle
    have hyu' : inner ℝ y u = -supportFn K (-u) := by rw [← hyu, inner_neg_right, neg_neg]
    linarith

theorem meanWidth_centralSymmetral {K : Set R3} (hK : IsConvexBody K) :
    meanWidth (centralSymmetral K) = meanWidth K := by
  have hΔ := centralSymmetral_isConvexBody hK
  rw [meanWidth_eq_two_expect_supportFn hΔ.isCompact hΔ.nonempty]
  unfold meanWidth
  have heq : (fun u : S2 => supportFn (centralSymmetral K) u.1) =
      fun u : S2 => (1 / 2 : ℝ) * (supportFn K u.1 + supportFn K (-u.1)) := by
    funext u
    rw [supportFn_centralSymmetral hK.isCompact hK.nonempty u.1]
    ring
  rw [heq, integral_const_mul]
  ring

theorem centralSymmetral_image_affine (K : Set R3) (M : R3 ≃L[ℝ] R3) (b : R3) :
    centralSymmetral ((fun x => M x + b) '' K) = M '' centralSymmetral K := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (x - y), ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub, add_sub_add_right_eq_sub]
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨M x + b, ⟨x, hx, rfl⟩, M y + b, ⟨y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub, add_sub_add_right_eq_sub]

theorem centralSymmetral_image_linearEquiv (K : Set R3) (M : R3 ≃L[ℝ] R3) :
    centralSymmetral (M '' K) = M '' centralSymmetral K := by
  simpa using centralSymmetral_image_affine K M 0

theorem centralSymmetral_translate (K : Set R3) (p₀ : R3) :
    centralSymmetral ((fun x => x - p₀) '' K) = centralSymmetral K := by
  have h := centralSymmetral_image_affine K (ContinuousLinearEquiv.refl ℝ R3) (-p₀)
  simpa [sub_eq_add_neg] using h

theorem centralSymmetral_unitCube : centralSymmetral unitCube = unitCube := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩ i
    have hxi : |x i| ≤ 1 := hx i
    have hyi : |y i| ≤ 1 := hy i
    change |(1 / 2 : ℝ) * (x i - y i)| ≤ 1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsub : |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
    linarith
  · intro hz
    refine ⟨z, hz, -z, fun i => by simpa using hz i, ?_⟩
    ext i
    change z i = (1 / 2 : ℝ) * (z i - -z i)
    ring

structure StrictPartition (α β : ℝ) where
  N : ℕ
  hN : 1 ≤ N
  t : Fin (N + 1) → ℝ
  strictMono : StrictMono t
  head_eq : t 0 = α
  last_eq : t (Fin.last N) = β

def cLength (C : Set R3) (γ : ℝ → R3) (α β : ℝ) : ℝ≥0∞ :=
  ⨆ P : StrictPartition α β,
    ∑ r : Fin P.N, ENNReal.ofReal (minkowskiNorm C (γ (P.t r.succ) - γ (P.t r.castSucc)))

def curveVar (C : Set R3) (γ : ℝ → R3) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ) (_ : Monotone t) (_ : ∀ i, t i ∈ Set.Icc a b),
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))

theorem curveVar_sum_le (C : Set R3) (γ : ℝ → R3) {a b : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (htab : ∀ i, t i ∈ Set.Icc a b) :
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ curveVar C γ a b :=
  le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le ht <| le_iSup_of_le htab le_rfl

theorem curveVar_le_iff (C : Set R3) (γ : ℝ → R3) (a b : ℝ) (M : ℝ≥0∞) :
    curveVar C γ a b ≤ M ↔
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t → (∀ i, t i ∈ Set.Icc a b) →
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ M := by
  simp only [curveVar, iSup_le_iff]

theorem curveVar_self (C : Set R3) (γ : ℝ → R3) (a : ℝ) :
    curveVar C γ a a = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [curveVar_le_iff]
  intro n t _ htaa
  have hzero : ∀ i : Fin n,
      ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) = 0 := fun i => by
    have h1 : t i.succ = a := le_antisymm (htaa i.succ).2 (htaa i.succ).1
    have h2 : t i.castSucc = a := le_antisymm (htaa i.castSucc).2 (htaa i.castSucc).1
    rw [h1, h2, sub_self, gauge_zero, ENNReal.ofReal_zero]
  simp [hzero]

theorem curveVar_mono_subinterval (C : Set R3) (γ : ℝ → R3) {a a' b' b : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) :
    curveVar C γ a' b' ≤ curveVar C γ a b := by
  rw [curveVar_le_iff]
  intro n t ht htab
  exact curveVar_sum_le C γ ht fun i => ⟨ha.trans (htab i).1, (htab i).2.trans hb⟩

private lemma exists_strictPartition_eq_sum (C : Set R3) (γ : ℝ → R3) {α β : ℝ} (hαβ : α < β) :
    ∀ (n : ℕ) (τ : Fin (n + 1) → ℝ), Monotone τ → τ 0 = α → τ (Fin.last n) = β →
      ∃ P : StrictPartition α β,
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) =
        ∑ r : Fin P.N, ENNReal.ofReal (gauge C (γ (P.t r.succ) - γ (P.t r.castSucc))) := by
  intro n
  induction n with
  | zero =>
    intro τ _ h0 hlast
    exact absurd (h0.symm.trans hlast) hαβ.ne
  | succ m ih =>
    intro τ hmono h0 hlast
    by_cases hdup : ∃ k : Fin (m + 1), τ k.castSucc = τ k.succ
    · rcases hdup with ⟨k, hk⟩
      let τ' : Fin (m + 1) → ℝ := fun j =>
        if j.val ≤ k.val then τ ⟨j.val, by omega⟩ else τ ⟨j.val + 1, by omega⟩
      have hmono' : Monotone τ' := by
        intro i j hij
        have hij_val : i.val ≤ j.val := hij
        dsimp only [τ']
        split_ifs with hik hjk hjk
        · exact hmono (show (⟨i.val, _⟩ : Fin (m + 2)) ≤ ⟨j.val, _⟩ from hij_val)
        · exact hmono (show (⟨i.val, _⟩ : Fin (m + 2)) ≤ ⟨j.val + 1, _⟩ by
            change i.val ≤ j.val + 1; omega)
        · omega
        · exact hmono (show (⟨i.val + 1, _⟩ : Fin (m + 2)) ≤ ⟨j.val + 1, _⟩ by
            change i.val + 1 ≤ j.val + 1; omega)
      have h0' : τ' 0 = α := by
        dsimp only [τ']
        simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
        exact h0
      have hlast' : τ' (Fin.last m) = β := by
        dsimp only [τ', Fin.val_last]
        split_ifs with hmk
        · have hkeq : k.val = m := by omega
          have h1 : (⟨m, by omega⟩ : Fin (m + 2)) = k.castSucc := by ext; simp [hkeq]
          have h2 : k.succ = Fin.last (m + 1) := by ext; simp [hkeq]
          rw [h1, hk, h2, hlast]
        · exact hlast
      obtain ⟨P, hP⟩ := ih τ' hmono' h0' hlast'
      refine ⟨P, ?_⟩
      rw [← hP]
      let term : Fin (m + 1) → ℝ≥0∞ := fun i =>
        ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc)))
      change ∑ i : Fin (m + 1), term i =
        ∑ j : Fin m, ENNReal.ofReal (gauge C (γ (τ' j.succ) - γ (τ' j.castSucc)))
      rw [Fin.sum_univ_succAbove term k]
      have hk_zero : term k = 0 := by
        dsimp only [term]
        rw [hk, sub_self, gauge_zero, ENNReal.ofReal_zero]
      rw [hk_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      by_cases hjk : j.val < k.val
      · have h_sa : (k.succAbove j).val = j.val :=
          Fin.succAbove_of_castSucc_lt k j hjk |> congrArg Fin.val
        have hs1 : τ' j.succ = τ (k.succAbove j).succ := by
          dsimp only [τ']
          have hle : j.succ.val ≤ k.val := by simp only [Fin.val_succ]; omega
          rw [ite_eq_left hle]
          congr 1; ext; simp [h_sa]
        have hc1 : τ' j.castSucc = τ (k.succAbove j).castSucc := by
          dsimp only [τ']
          have hle : j.castSucc.val ≤ k.val := by simp only [Fin.val_castSucc]; omega
          rw [ite_eq_left hle]
          congr 1; ext; simp [h_sa]
        rw [hs1, hc1]
      · have hjk_ge : k.val ≤ j.val := Nat.le_of_not_lt hjk
        have h_sa : (k.succAbove j).val = j.val + 1 :=
          Fin.succAbove_of_le_castSucc k j hjk_ge |> congrArg Fin.val
        have hs1 : τ' j.succ = τ (k.succAbove j).succ := by
          dsimp only [τ']
          have hnot : ¬ j.succ.val ≤ k.val := by simp only [Fin.val_succ]; omega
          rw [ite_eq_right hnot]
          congr 1; ext; simp [h_sa]
        have hc1 : τ' j.castSucc = τ (k.succAbove j).castSucc := by
          dsimp only [τ']
          by_cases heq : j.val = k.val
          · have hle : j.castSucc.val ≤ k.val := by simp [heq]
            rw [ite_eq_left hle]
            have hidx1 : (⟨j.castSucc.val, by omega⟩ : Fin (m + 2)) = k.castSucc := by
              ext; simp [heq]
            have hidx2 : (k.succAbove j).castSucc = k.succ := by
              ext; simp [h_sa, heq]
            rw [hidx1, hidx2, hk]
          · have hnot : ¬ j.castSucc.val ≤ k.val := by simp only [Fin.val_castSucc]; omega
            rw [ite_eq_right hnot]
            congr 1; ext; simp [h_sa]
        rw [hs1, hc1]
    · push Not at hdup
      have hstrict : StrictMono τ := Fin.strictMono_iff_lt_succ.mpr fun k =>
        lt_of_le_of_ne (hmono (Fin.castSucc_le_succ k)) (hdup k)
      exact ⟨⟨m + 1, by omega, τ, hstrict, h0, hlast⟩, rfl⟩

theorem cLength_eq_curveVar (C : Set R3) (γ : ℝ → R3) {α β : ℝ} (hαβ : α ≤ β) :
    cLength C γ α β = curveVar C γ α β := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · rw [curveVar_self]
    have hemp : IsEmpty (StrictPartition α α) := ⟨fun P => by
      have hP_pos := P.hN
      have h0last : (0 : Fin (P.N + 1)) < Fin.last P.N := by
        change 0 < P.N; omega
      have := P.strictMono h0last
      rw [P.head_eq, P.last_eq] at this
      exact lt_irrefl α this⟩
    simp [cLength]
  · apply le_antisymm
    · refine iSup_le fun P => ?_
      refine curveVar_sum_le C γ P.strictMono.monotone fun i => ?_
      exact ⟨P.head_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le i)),
        (P.strictMono.monotone (Fin.le_last i)).trans P.last_eq.le⟩
    · rw [curveVar_le_iff]
      intro n t ht htab
      let τ : Fin ((n + 2) + 1) → ℝ := fun i =>
        if hi0 : i.val = 0 then α
        else if hil : i.val ≤ n + 1 then t ⟨i.val - 1, by omega⟩
        else β
      have hτ_mono : Monotone τ := by
        intro i j hij
        have hij_v : i.val ≤ j.val := hij
        dsimp only [τ]
        split_ifs with hi0 hj0 _ hil hj0 _ hil hj0
        · exact le_rfl
        · exact (htab _).1
        · exact hlt.le
        · omega
        · exact ht (show (⟨i.val - 1, _⟩ : Fin (n + 1)) ≤ ⟨j.val - 1, _⟩ by
            change i.val - 1 ≤ j.val - 1; omega)
        · exact (htab _).2
        · omega
        · omega
        · exact le_rfl
      have hτ0 : τ 0 = α := by simp [τ]
      have hτlast : τ (Fin.last (n + 2)) = β := by simp [τ]
      obtain ⟨P, hP⟩ := exists_strictPartition_eq_sum C γ hlt (n + 2) τ hτ_mono hτ0 hτlast
      have hsub : ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤
          ∑ i : Fin (n + 2), ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
        let f : Fin (n + 2) → ℝ≥0∞ := fun i =>
          ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc)))
        change _ ≤ ∑ i : Fin (n + 2), f i
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have hmid : ∑ r : Fin n, f r.castSucc.succ =
            ∑ r : Fin n, ENNReal.ofReal (gauge C (γ (t r.succ) - γ (t r.castSucc))) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [f, τ]
          have h1 : r.castSucc.succ.succ.val ≠ 0 := by simp
          have h2 : r.castSucc.succ.succ.val ≤ n + 1 := by simp
          have h3 : r.castSucc.succ.castSucc.val ≠ 0 := by simp
          have h4 : r.castSucc.succ.castSucc.val ≤ n + 1 := by simp
          simp only [h1, h2, h3, h4, ↓reduceDIte]
          have hi1 : (⟨r.castSucc.succ.succ.val - 1, by omega⟩ : Fin (n + 1)) = r.succ := by
            ext; simp
          have hi2 : (⟨r.castSucc.succ.castSucc.val - 1, by omega⟩ : Fin (n + 1)) = r.castSucc := by
            ext; simp
          rw [hi1, hi2]
        rw [hmid]
        calc ∑ r : Fin n, ENNReal.ofReal (gauge C (γ (t r.succ) - γ (t r.castSucc)))
            = 0 + (∑ r : Fin n,
                ENNReal.ofReal (gauge C (γ (t r.succ) - γ (t r.castSucc))) + 0) := by
              simp
          _ ≤ f 0 + (∑ r : Fin n, ENNReal.ofReal (gauge C (γ (t r.succ) - γ (t r.castSucc))) +
              f (Fin.last n).succ) :=
              add_le_add bot_le (add_le_add le_rfl bot_le)
      exact hsub.trans (hP.le.trans (le_iSup (fun Q : StrictPartition α β =>
        ∑ r : Fin Q.N, ENNReal.ofReal (minkowskiNorm C (γ (Q.t r.succ) - γ (Q.t r.castSucc)))) P))

theorem cLength_self (C : Set R3) (γ : ℝ → R3) (a : ℝ) :
    cLength C γ a a = 0 := by
  rw [cLength_eq_curveVar C γ le_rfl, curveVar_self]

theorem cLength_sum_le (C : Set R3) (γ : ℝ → R3) {α β : ℝ} (hαβ : α ≤ β) {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (htab : ∀ i, t i ∈ Set.Icc α β) :
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ cLength C γ α β := by
  rw [cLength_eq_curveVar C γ hαβ]
  exact curveVar_sum_le C γ ht htab

private structure VarPartition (a b : ℝ) where
  n : ℕ
  t : Fin (n + 1) → ℝ
  mono : Monotone t
  mem : ∀ i, t i ∈ Set.Icc a b

private noncomputable def VarPartition.sum (C : Set R3) (γ : ℝ → R3) {a b : ℝ}
    (p : VarPartition a b) : ℝ≥0∞ :=
  ∑ i : Fin p.n, ENNReal.ofReal (gauge C (γ (p.t i.succ) - γ (p.t i.castSucc)))

private lemma curveVar_eq_iSup_partition (C : Set R3) (γ : ℝ → R3) (a b : ℝ) :
    curveVar C γ a b = ⨆ p : VarPartition a b, p.sum C γ := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htab
    exact le_iSup (fun p : VarPartition a b => p.sum C γ) ⟨n, t, ht, htab⟩
  · exact iSup_le fun p => curveVar_sum_le C γ p.mono p.mem

theorem curveVar_add {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (γ : ℝ → R3) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    curveVar C γ a c = curveVar C γ a b + curveVar C γ b c := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htac
    let tL : Fin (n + 1) → ℝ := fun i => min (t i) b
    let tR : Fin (n + 1) → ℝ := fun i => max (t i) b
    have htL_mono : Monotone tL := fun i j hij => min_le_min_right b (ht hij)
    have htR_mono : Monotone tR := fun i j hij => max_le_max_right b (ht hij)
    have htL_mem : ∀ i, tL i ∈ Set.Icc a b := fun i => ⟨le_min (htac i).1 hab, min_le_right _ _⟩
    have htR_mem : ∀ i, tR i ∈ Set.Icc b c := fun i => ⟨le_max_right _ _, max_le (htac i).2 hbc⟩
    have hterm : ∀ i : Fin n,
        ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤
          ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc))) +
          ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc))) := by
      intro i
      rw [← ENNReal.ofReal_add (gauge_nonneg _) (gauge_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set x : ℝ := t i.castSucc
      set y : ℝ := t i.succ
      have hxy : x ≤ y := ht (Fin.castSucc_le_succ i)
      change gauge C (γ y - γ x) ≤
        gauge C (γ (min y b) - γ (min x b)) + gauge C (γ (max y b) - γ (max x b))
      by_cases hyb : y ≤ b
      · have hxb : x ≤ b := hxy.trans hyb
        rw [min_eq_left hyb, min_eq_left hxb, max_eq_right hyb, max_eq_right hxb,
          sub_self, gauge_zero, add_zero]
      · push Not at hyb
        by_cases hbx : b ≤ x
        · rw [min_eq_right hyb.le, min_eq_right hbx, max_eq_left hyb.le, max_eq_left hbx,
            sub_self, gauge_zero, zero_add]
        · push Not at hbx
          rw [min_eq_right hyb.le, min_eq_left hbx.le, max_eq_left hyb.le, max_eq_right hbx.le]
          have hsplit : γ y - γ x = (γ b - γ x) + (γ y - γ b) := by abel
          rw [hsplit]
          exact convexBody_gauge_add_le hC h0 (γ b - γ x) (γ y - γ b)
    calc ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))
        ≤ ∑ i : Fin n, (ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc))) +
            ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc)))) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc)))) +
          (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc)))) :=
          Finset.sum_add_distrib
      _ ≤ curveVar C γ a b + curveVar C γ b c :=
          add_le_add (curveVar_sum_le C γ htL_mono htL_mem) (curveVar_sum_le C γ htR_mono htR_mem)
  · rw [curveVar_eq_iSup_partition C γ a b, curveVar_eq_iSup_partition C γ b c]
    have instLeft : Nonempty (VarPartition a b) :=
      ⟨⟨0, fun _ => a, monotone_const, fun _ => ⟨le_rfl, hab⟩⟩⟩
    have instRight : Nonempty (VarPartition b c) :=
      ⟨⟨0, fun _ => b, monotone_const, fun _ => ⟨le_rfl, hbc⟩⟩⟩
    rw [ENNReal.iSup_add]
    refine iSup_le fun p₁ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun p₂ => ?_
    let N : ℕ := (p₁.n + 1) + p₂.n
    let t : Fin (N + 1) → ℝ := fun i =>
      if h : i.val ≤ p₁.n then p₁.t ⟨i.val, by omega⟩
      else p₂.t ⟨i.val - (p₁.n + 1), by omega⟩
    have ht_mono : Monotone t := by
      intro i j hij
      dsimp only [t]
      split_ifs with hi hj hj
      · exact p₁.mono (show (⟨i.val, _⟩ : Fin (p₁.n + 1)) ≤ ⟨j.val, _⟩ from hij)
      · exact (p₁.mem _).2.trans (p₂.mem _).1
      · omega
      · exact p₂.mono (show
        (⟨i.val - (p₁.n + 1), _⟩ : Fin (p₂.n + 1)) ≤ ⟨j.val - (p₁.n + 1), _⟩ from
          Nat.sub_le_sub_right hij _)
    have ht_mem : ∀ i, t i ∈ Set.Icc a c := by
      intro i
      dsimp only [t]
      split_ifs with hi
      · exact ⟨(p₁.mem _).1, (p₁.mem _).2.trans hbc⟩
      · exact ⟨hab.trans (p₂.mem _).1, (p₂.mem _).2⟩
    have hsum_le : p₁.sum C γ + p₂.sum C γ ≤
        ∑ i : Fin N, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) := by
      let f : Fin ((p₁.n + 1) + p₂.n) → ℝ≥0∞ := fun i =>
        ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))
      change p₁.sum C γ + p₂.sum C γ ≤ ∑ i : Fin ((p₁.n + 1) + p₂.n), f i
      rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
      have hleft : ∑ i : Fin p₁.n, f (Fin.castAdd p₂.n i.castSucc) = p₁.sum C γ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (Fin.castAdd p₂.n i.castSucc).succ.val ≤ p₁.n := by
          simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_castSucc]; omega
        have h2 : (Fin.castAdd p₂.n i.castSucc).castSucc.val ≤ p₁.n := by
          simp only [Fin.val_castSucc, Fin.val_castAdd]; omega
        simp only [f, t, h1, h2, ↓reduceDIte]
        rfl
      have hright : ∑ j : Fin p₂.n, f (Fin.natAdd (p₁.n + 1) j) = p₂.sum C γ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ¬ ((Fin.natAdd (p₁.n + 1) j).succ.val ≤ p₁.n) := by
          simp only [Fin.val_succ, Fin.val_natAdd]; omega
        have h2 : ¬ ((Fin.natAdd (p₁.n + 1) j).castSucc.val ≤ p₁.n) := by
          simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        simp only [f, t, h1, h2, ↓reduceDIte]
        have hs1 : (⟨(Fin.natAdd (p₁.n + 1) j).succ.val - (p₁.n + 1), by omega⟩ : Fin (p₂.n + 1)) =
            j.succ := by ext; simp only [Fin.val_succ, Fin.val_natAdd]; omega
        have hs2 :
            (⟨(Fin.natAdd (p₁.n + 1) j).castSucc.val - (p₁.n + 1), by omega⟩ : Fin (p₂.n + 1)) =
            j.castSucc := by ext; simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        rw [hs1, hs2]
      rw [hleft, hright]
      calc p₁.sum C γ + p₂.sum C γ
          = (p₁.sum C γ + 0) + p₂.sum C γ := by rw [add_zero]
        _ ≤ (p₁.sum C γ + f (Fin.castAdd p₂.n (Fin.last p₁.n))) + p₂.sum C γ :=
          add_le_add (add_le_add le_rfl bot_le) le_rfl
    exact hsum_le.trans (curveVar_sum_le C γ ht_mono ht_mem)

theorem cLength_add {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (γ : ℝ → R3) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    cLength C γ a c = cLength C γ a b + cLength C γ b c := by
  rw [cLength_eq_curveVar C γ (hab.trans hbc), cLength_eq_curveVar C γ hab,
    cLength_eq_curveVar C γ hbc]
  exact curveVar_add hC h0 γ hab hbc

private lemma curveVar_right_cont {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc a b, t₀ ≤ t → t < t₀ + δ →
      (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal < ε := by
  have hfin_rb : curveVar C γ t₀ b < ⊤ :=
    (curveVar_mono_subinterval C γ ht₀.1 le_rfl).trans_lt hfin
  let L : ℝ := (curveVar C γ t₀ b).toReal
  have hL_eq : ENNReal.ofReal L = curveVar C γ t₀ b := ENNReal.ofReal_toReal hfin_rb.ne
  by_cases hL : L ≤ ε / 2
  · refine ⟨1, zero_lt_one, fun t ht ht₀t _ => ?_⟩
    have hadd1 := curveVar_add hC h0 γ ht₀.1 ht₀t
    have hfin_t₀ : curveVar C γ a t₀ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin).ne
    have hfin_mid : curveVar C γ t₀ t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht₀.1 ht.2).trans_lt hfin).ne
    have hdiff : (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal =
        (curveVar C γ t₀ t).toReal := by
      rw [hadd1, ENNReal.toReal_add hfin_t₀ hfin_mid]; ring
    rw [hdiff]
    have hle : (curveVar C γ t₀ t).toReal ≤ L :=
      ENNReal.toReal_mono hfin_rb.ne (curveVar_mono_subinterval C γ le_rfl ht.2)
    linarith
  · push Not at hL
    have hlt : ENNReal.ofReal (L - ε / 2) < curveVar C γ t₀ b := by
      rw [← hL_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hex : ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (_ : Monotone τ) (_ : ∀ i, τ i ∈ Set.Icc t₀ b),
        ENNReal.ofReal (L - ε / 2) <
          ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
      by_contra hno
      push Not at hno
      exact hlt.not_ge ((curveVar_le_iff C γ t₀ b _).mpr hno)
    obtain ⟨n, τ, hτ_mono, hτ_mem, hτ_gt⟩ := hex
    have hgt_real : L - ε / 2 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at hτ_gt
      have hpos_sum : 0 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_eq_zero.mpr hle] at hτ_gt
        exact not_lt_of_ge bot_le hτ_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hτ_gt
    have hex_gt : ∃ i : Fin (n + 1), t₀ < τ i := by
      by_contra hall; push Not at hall
      have hzero : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : τ i.succ = t₀ := le_antisymm (hall i.succ) (hτ_mem i.succ).1
        have h2 : τ i.castSucc = t₀ := le_antisymm (hall i.castSucc) (hτ_mem i.castSucc).1
        rw [h1, h2, sub_self, gauge_zero]
      linarith
    classical
    let S_gt : Finset (Fin (n + 1)) := Finset.univ.filter fun i => t₀ < τ i
    have hS_ne : S_gt.Nonempty := by
      obtain ⟨i, hi⟩ := hex_gt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin (n + 1) := S_gt.min' hS_ne
    have hj_gt : t₀ < τ j := (Finset.mem_filter.mp (Finset.min'_mem S_gt hS_ne)).2
    have hj_min : ∀ i : Fin (n + 1), t₀ < τ i → j ≤ i := fun i hi =>
      Finset.min'_le S_gt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hcont_g : ContinuousOn (fun t => gauge C (γ t - γ t₀)) (Set.Icc a b) :=
      (convexBody_gauge_continuous hC h0).comp_continuousOn (hγ.sub continuousOn_const)
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousOn_iff.mp hcont_g t₀ ht₀ (ε / 2) (half_pos hε)
    let δ : ℝ := min δ₁ (τ j - t₀)
    have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hj_gt)
    refine ⟨δ, hδ_pos, fun t ht ht₀t ht_lt => ?_⟩
    have ht_lt_τj : t < τ j := by
      have : δ ≤ τ j - t₀ := min_le_right _ _
      linarith
    have hg_small : gauge C (γ t - γ t₀) < ε / 2 := by
      have hdist : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀t)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hbnd := hδ₁_bound t ht hdist
      rw [sub_self, gauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg _)] at hbnd
      exact hbnd
    let τ' : Fin (n + 1) → ℝ := fun i => max t (τ i)
    have hτ'_mono : Monotone τ' := fun i₁ i₂ h => max_le_max_left t (hτ_mono h)
    have hτ'_mem : ∀ i, τ' i ∈ Set.Icc t b := fun i => ⟨le_max_left _ _, max_le ht.2 (hτ_mem i).2⟩
    have hsum_cmp : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
        (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t - γ t₀) := by
      have hterm_le : ∀ i : Fin n,
          gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
            gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.succ = j then gauge C (γ t - γ t₀) else 0 := by
        intro i
        by_cases h1 : t₀ < τ i.castSucc
        · have hj1 : j ≤ i.castSucc := hj_min i.castSucc h1
          have h1' : t ≤ τ i.castSucc := ht_lt_τj.le.trans (hτ_mono hj1)
          have h2' : t ≤ τ i.succ := h1'.trans (hτ_mono (Fin.castSucc_le_succ i))
          have hne : i.succ ≠ j := by
            intro heq
            have : i.succ.val ≤ i.castSucc.val := heq.symm ▸ hj1
            simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
          simp only [τ', max_eq_right h1', max_eq_right h2', hne, ↓reduceIte, add_zero, le_rfl]
        · push Not at h1
          have hτ_cast : τ i.castSucc = t₀ := le_antisymm h1 (hτ_mem i.castSucc).1
          by_cases h2 : t₀ < τ i.succ
          · have hj2 : j ≤ i.succ := hj_min i.succ h2
            have heq : i.succ = j := by
              by_contra hne
              have hj_lt : j < i.succ := lt_of_le_of_ne hj2 (Ne.symm hne)
              have hj_le_cast : j ≤ i.castSucc := by
                change j.val ≤ i.val; have : j.val < i.val + 1 := hj_lt; omega
              have : t₀ < τ i.castSucc := lt_of_lt_of_le hj_gt (hτ_mono hj_le_cast)
              linarith
            simp only [τ', hτ_cast, max_eq_left ht₀t, heq, max_eq_right ht_lt_τj.le, ↓reduceIte]
            have hsplit : γ (τ j) - γ t₀ = (γ (τ j) - γ t) + (γ t - γ t₀) := by abel
            rw [hsplit]; exact convexBody_gauge_add_le hC h0 _ _
          · push Not at h2
            have hτ_succ : τ i.succ = t₀ := le_antisymm h2 (hτ_mem i.succ).1
            simp only [τ', hτ_cast, hτ_succ, sub_self, gauge_zero, max_eq_left ht₀t, zero_add]
            split_ifs
            · exact gauge_nonneg _
            · exact le_rfl
      calc ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc))
          ≤ ∑ i : Fin n, (gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.succ = j then gauge C (γ t - γ t₀) else 0) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) +
            ∑ i : Fin n, (if i.succ = j then gauge C (γ t - γ t₀) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t - γ t₀) := by
            apply add_le_add le_rfl
            by_cases hj0 : j.val = 0
            · have hnone : ∀ i : Fin n, i.succ ≠ j := fun i heq => by
                have := congrArg Fin.val heq; simp [hj0] at this
              simp [hnone, gauge_nonneg]
            · let i₀ : Fin n := ⟨j.val - 1, by omega⟩
              have hi₀ : i₀.succ = j := by ext; simp [i₀]; omega
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro i _ hine
                have hne : i.succ ≠ j := fun heq => hine (Fin.succ_injective n (heq.trans hi₀.symm))
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    have hfin_tb : curveVar C γ t b ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht.1 le_rfl).trans_lt hfin).ne
    have hτ'_le : ∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) ≤
        (curveVar C γ t b).toReal := by
      have h1 := curveVar_sum_le C γ hτ'_mono hτ'_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin_tb).mp h1
    have hadd_at := curveVar_add hC h0 γ ht₀.1 ht₀t
    have hadd_tb := curveVar_add hC h0 γ ht₀t ht.2
    have hfin_t₀ : curveVar C γ a t₀ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin).ne
    have hfin_mid : curveVar C γ t₀ t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht₀.1 ht.2).trans_lt hfin).ne
    have hdiff1 : (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal =
        (curveVar C γ t₀ t).toReal := by
      rw [hadd_at, ENNReal.toReal_add hfin_t₀ hfin_mid]; ring
    have hdiff2 : L = (curveVar C γ t₀ t).toReal + (curveVar C γ t b).toReal := by
      dsimp only [L]; rw [hadd_tb, ENNReal.toReal_add hfin_mid hfin_tb]
    linarith

private lemma curveVar_left_cont {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc a b, t ≤ t₀ → t₀ - δ < t →
      (curveVar C γ a t₀).toReal - (curveVar C γ a t).toReal < ε := by
  have hfin_lt : curveVar C γ a t₀ < ⊤ :=
    (curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin
  let L : ℝ := (curveVar C γ a t₀).toReal
  have hL_eq : ENNReal.ofReal L = curveVar C γ a t₀ := ENNReal.ofReal_toReal hfin_lt.ne
  by_cases hL : L ≤ ε / 2
  · refine ⟨1, zero_lt_one, fun t _ _ _ => ?_⟩
    have hnonneg : 0 ≤ (curveVar C γ a t).toReal := ENNReal.toReal_nonneg
    linarith
  · push Not at hL
    have hlt : ENNReal.ofReal (L - ε / 2) < curveVar C γ a t₀ := by
      rw [← hL_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hex : ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (_ : Monotone τ) (_ : ∀ i, τ i ∈ Set.Icc a t₀),
        ENNReal.ofReal (L - ε / 2) <
          ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
      by_contra hno; push Not at hno
      exact hlt.not_ge ((curveVar_le_iff C γ a t₀ _).mpr hno)
    obtain ⟨n, τ, hτ_mono, hτ_mem, hτ_gt⟩ := hex
    have hgt_real : L - ε / 2 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at hτ_gt
      have hpos_sum : 0 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_eq_zero.mpr hle] at hτ_gt
        exact not_lt_of_ge bot_le hτ_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hτ_gt
    have hex_lt : ∃ i : Fin (n + 1), τ i < t₀ := by
      by_contra hall; push Not at hall
      have hzero : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : τ i.succ = t₀ := le_antisymm (hτ_mem i.succ).2 (hall i.succ)
        have h2 : τ i.castSucc = t₀ := le_antisymm (hτ_mem i.castSucc).2 (hall i.castSucc)
        rw [h1, h2, sub_self, gauge_zero]
      linarith
    classical
    let S_lt : Finset (Fin (n + 1)) := Finset.univ.filter fun i => τ i < t₀
    have hS_ne : S_lt.Nonempty := by
      obtain ⟨i, hi⟩ := hex_lt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin (n + 1) := S_lt.max' hS_ne
    have hj_lt : τ j < t₀ := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)).2
    have hj_max : ∀ i : Fin (n + 1), τ i < t₀ → i ≤ j := fun i hi =>
      Finset.le_max' S_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hcont_g : ContinuousOn (fun t => gauge C (γ t₀ - γ t)) (Set.Icc a b) :=
      (convexBody_gauge_continuous hC h0).comp_continuousOn (continuousOn_const.sub hγ)
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousOn_iff.mp hcont_g t₀ ht₀ (ε / 2) (half_pos hε)
    let δ : ℝ := min δ₁ (t₀ - τ j)
    have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hj_lt)
    refine ⟨δ, hδ_pos, fun t ht htt₀ ht_gt => ?_⟩
    have hτj_lt_t : τ j < t := by
      have : δ ≤ t₀ - τ j := min_le_right _ _
      linarith
    have hg_small : gauge C (γ t₀ - γ t) < ε / 2 := by
      have hdist : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htt₀)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hbnd := hδ₁_bound t ht hdist
      rw [sub_self, gauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg _)] at hbnd
      exact hbnd
    let τ' : Fin (n + 1) → ℝ := fun i => min t (τ i)
    have hτ'_mono : Monotone τ' := fun i₁ i₂ h => min_le_min_left t (hτ_mono h)
    have hτ'_mem : ∀ i, τ' i ∈ Set.Icc a t := fun i => ⟨le_min ht.1 (hτ_mem i).1, min_le_left _ _⟩
    have hsum_cmp : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
        (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t₀ - γ t) := by
      have hterm_le : ∀ i : Fin n,
          gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
            gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.castSucc = j then gauge C (γ t₀ - γ t) else 0 := by
        intro i
        by_cases h2 : τ i.succ < t₀
        · have hj2 : i.succ ≤ j := hj_max i.succ h2
          have h2' : τ i.succ ≤ t := (hτ_mono hj2).trans hτj_lt_t.le
          have h1' : τ i.castSucc ≤ t := (hτ_mono (Fin.castSucc_le_succ i)).trans h2'
          have hne : i.castSucc ≠ j := by
            intro heq
            have : i.succ.val ≤ i.castSucc.val := heq ▸ hj2
            simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
          simp only [τ', min_eq_right h1', min_eq_right h2', hne, ↓reduceIte, add_zero, le_rfl]
        · push Not at h2
          have hτ_succ : τ i.succ = t₀ := le_antisymm (hτ_mem i.succ).2 h2
          by_cases h1 : τ i.castSucc < t₀
          · have hj1 : i.castSucc ≤ j := hj_max i.castSucc h1
            have heq : i.castSucc = j := by
              by_contra hne
              have hcast_lt : i.castSucc < j := lt_of_le_of_ne hj1 hne
              have hsucc_le : i.succ ≤ j := by
                change i.val + 1 ≤ j.val; have : i.val < j.val := hcast_lt; omega
              have : τ i.succ < t₀ := lt_of_le_of_lt (hτ_mono hsucc_le) hj_lt
              linarith
            simp only [τ', hτ_succ, min_eq_left htt₀, heq, min_eq_right hτj_lt_t.le, ↓reduceIte]
            have hsplit : γ t₀ - γ (τ j) = (γ t - γ (τ j)) + (γ t₀ - γ t) := by abel
            rw [hsplit]; exact convexBody_gauge_add_le hC h0 _ _
          · push Not at h1
            have hτ_cast : τ i.castSucc = t₀ := le_antisymm (hτ_mem i.castSucc).2 h1
            simp only [τ', hτ_cast, hτ_succ, sub_self, gauge_zero, min_eq_left htt₀, zero_add]
            split_ifs
            · exact gauge_nonneg _
            · exact le_rfl
      calc ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc))
          ≤ ∑ i : Fin n, (gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.castSucc = j then gauge C (γ t₀ - γ t) else 0) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) +
            ∑ i : Fin n, (if i.castSucc = j then gauge C (γ t₀ - γ t) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t₀ - γ t) := by
            apply add_le_add le_rfl
            by_cases hjn : j.val < n
            · let i₀ : Fin n := ⟨j.val, hjn⟩
              have hi₀ : i₀.castSucc = j := by ext; rfl
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro i _ hine
                have hne : i.castSucc ≠ j := fun heq =>
                  hine (Fin.castSucc_injective n (heq.trans hi₀.symm))
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
            · have hnone : ∀ i : Fin n, i.castSucc ≠ j := fun i heq => by
                have := congrArg Fin.val heq; simp at this; omega
              simp [hnone, gauge_nonneg]
    have hfin_at : curveVar C γ a t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht.2).trans_lt hfin).ne
    have hτ'_le : ∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) ≤
        (curveVar C γ a t).toReal := by
      have h1 := curveVar_sum_le C γ hτ'_mono hτ'_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin_at).mp h1
    linarith

theorem cLength_continuousOn {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : cLength C γ a b < ⊤) :
    ContinuousOn (fun θ => (cLength C γ a θ).toReal) (Set.Icc a b) ∧
      MonotoneOn (fun θ => (cLength C γ a θ).toReal) (Set.Icc a b) := by
  have hfin_var : curveVar C γ a b < ⊤ := by rwa [← cLength_eq_curveVar C γ hab]
  have heq : Set.EqOn (fun θ => (curveVar C γ a θ).toReal)
      (fun θ => (cLength C γ a θ).toReal) (Set.Icc a b) := fun θ hθ => by
    dsimp only
    rw [cLength_eq_curveVar C γ hθ.1]
  have hmono : MonotoneOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) := by
    intro θ₁ _ θ₂ hθ₂ hle
    have hfin2 : curveVar C γ a θ₂ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl hθ₂.2).trans_lt hfin_var).ne
    exact ENNReal.toReal_mono hfin2 (curveVar_mono_subinterval C γ le_rfl hle)
  have hcont : ContinuousOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    obtain ⟨δR, hδR, hR⟩ := curveVar_right_cont hC h0 hγ hfin_var ht₀ hε
    obtain ⟨δL, hδL, hL⟩ := curveVar_left_cont hC h0 hγ hfin_var ht₀ hε
    refine ⟨min δR δL, lt_min hδR hδL, fun t ht hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total t₀ t with hle | hle
    · have ht_lt : t < t₀ + δR := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
        have : min δR δL ≤ δR := min_le_left _ _
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr (hmono ht₀ ht hle))]
      exact hR t ht hle ht_lt
    · have ht_gt : t₀ - δL < t := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
        have : min δR δL ≤ δL := min_le_right _ _
        linarith
      rw [abs_of_nonpos (sub_nonpos.mpr (hmono ht ht₀ hle)), neg_sub]
      exact hL t ht hle ht_gt
  refine ⟨hcont.congr heq.symm, ?_⟩
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [← heq hθ₁, ← heq hθ₂]
  exact hmono hθ₁ hθ₂ hle

theorem cLength_le_liminf {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℕ → ℝ → R3} {γ₀ : ℝ → R3} {α β : ℝ}
    (hconv : ∀ θ ∈ Set.Icc α β, Tendsto (fun k => γ k θ) atTop (𝓝 (γ₀ θ))) :
    cLength C γ₀ α β ≤ Filter.liminf (fun k => cLength C (γ k) α β) atTop := by
  refine iSup_le fun P => ?_
  let S : ℕ → ℝ≥0∞ := fun k =>
    ∑ r : Fin P.N, ENNReal.ofReal (gauge C (γ k (P.t r.succ) - γ k (P.t r.castSucc)))
  let S₀ : ℝ≥0∞ :=
    ∑ r : Fin P.N, ENNReal.ofReal (gauge C (γ₀ (P.t r.succ) - γ₀ (P.t r.castSucc)))
  have hmem : ∀ i : Fin (P.N + 1), P.t i ∈ Set.Icc α β := fun i =>
    ⟨P.head_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le i)),
     (P.strictMono.monotone (Fin.le_last i)).trans P.last_eq.le⟩
  have hS_tendsto : Tendsto S atTop (𝓝 S₀) := by
    refine tendsto_finsetSum _ fun r _ => ?_
    have hdiff : Tendsto (fun k => γ k (P.t r.succ) - γ k (P.t r.castSucc)) atTop
        (𝓝 (γ₀ (P.t r.succ) - γ₀ (P.t r.castSucc))) :=
      (hconv _ (hmem r.succ)).sub (hconv _ (hmem r.castSucc))
    have hgauge : Tendsto (fun k => gauge C (γ k (P.t r.succ) - γ k (P.t r.castSucc))) atTop
        (𝓝 (gauge C (γ₀ (P.t r.succ) - γ₀ (P.t r.castSucc)))) :=
      (convexBody_gauge_continuous hC h0).continuousAt.tendsto.comp hdiff
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgauge
  calc S₀ = Filter.liminf S atTop := hS_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf (fun k => cLength C (γ k) α β) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun k =>
        le_iSup (fun Q : StrictPartition α β =>
          ∑ r : Fin Q.N, ENNReal.ofReal
            (minkowskiNorm C (γ k (Q.t r.succ) - γ k (Q.t r.castSucc)))) P)

def dirLine (x ξ : R3) : Set R3 :=
  {y : R3 | ∃ t : ℝ, y = x + t • ξ}

def IsTangentLine (K : Set R3) (ξ : R3) (L : Set R3) : Prop :=
  (∃ x₀ : R3, L = dirLine x₀ ξ) ∧ (L ∩ K).Nonempty ∧ L ∩ interior K = ∅

def shadowBoundary (K : Set R3) (ξ : R3) : Set R3 :=
  {x ∈ frontier K | dirLine x ξ ∩ interior K = ∅}

theorem mem_shadowBoundary_iff_tangentLine {K : Set R3} (hK : IsConvexBody K)
    (ξ : R3) {x : R3} :
    x ∈ shadowBoundary K ξ ↔ x ∈ frontier K ∧ IsTangentLine K ξ (dirLine x ξ) := by
  refine ⟨fun ⟨hxfr, hdisj⟩ => ⟨hxfr, ⟨x, rfl⟩, ⟨x, ⟨0, by simp⟩,
    (convexBody_frontier_eq hK ▸ hxfr).1⟩, hdisj⟩,
    fun ⟨hxfr, _, _, hdisj⟩ => ⟨hxfr, hdisj⟩⟩

def IsSegmentFree (K : Set R3) (ξ : R3) : Prop :=
  ∀ x ∈ frontier K, ∀ y ∈ frontier K, x ≠ y →
    segment ℝ x y ⊆ frontier K → ¬ ∃ t : ℝ, y - x = t • ξ

def segmentFreeDirs (K : Set R3) : Set S2 :=
  {ξ : S2 | IsSegmentFree K ξ.1}

theorem theorem_elr_segment_free_measure_zero {K : Set R3} (hK : IsConvexBody K) :
    MeasurableSet (segmentFreeDirs K) ∧
    σSphere (Set.univ \ segmentFreeDirs K) = 0 ∧
    σSphere (segmentFreeDirs K) = 1 := by
  have h := SegmentFreeAux.elr_segFreeSet_measurable_and_measure_one (K := K) hK
  have heq : segmentFreeDirs K = SegmentFreeAux.segFreeSet K := rfl
  have hdiff : Set.univ \ segmentFreeDirs K = (SegmentFreeAux.segFreeSet K)ᶜ := by
    rw [heq, Set.compl_eq_univ_sdiff]
  exact ⟨heq ▸ h.1, hdiff ▸ h.2.1, heq ▸ h.2.2⟩

theorem lemma_separation_closest_point {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Set V} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {y₀ : V} (hy₀ : y₀ ∉ Q) :
    ∃ q₀ ∈ Q, (∀ q ∈ Q, ‖y₀ - q₀‖ ≤ ‖y₀ - q‖) ∧
      y₀ - q₀ ≠ 0 ∧ ∀ q ∈ Q, inner ℝ (y₀ - q₀) q ≤ inner ℝ (y₀ - q₀) y₀ - ‖y₀ - q₀‖ ^ 2 := by
  obtain ⟨q₁, hq₁⟩ := hQ_ne
  let R : ℝ := ‖y₀ - q₁‖
  let Q₀ : Set V := Q ∩ Metric.closedBall y₀ R
  have hQ₀_compact : IsCompact Q₀ := (isCompact_closedBall y₀ R).inter_left hQ_closed
  have hQ₀_ne : Q₀.Nonempty := ⟨q₁, hq₁,
    by simp [Metric.mem_closedBall, dist_eq_norm, R, norm_sub_rev]⟩
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hQ₀_compact.exists_isMinOn hQ₀_ne
    (continuous_const.sub continuous_id).norm.continuousOn
  have hq₀ : q₀ ∈ Q := hq₀_mem.1
  have hmin : ∀ q ∈ Q, ‖y₀ - q₀‖ ≤ ‖y₀ - q‖ := by
    intro q hq
    by_cases hqR : ‖y₀ - q‖ ≤ R
    · exact hq₀_min ⟨hq, by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hqR⟩
    · push Not at hqR
      have hq₀R : ‖y₀ - q₀‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hq₀_mem.2
      exact hq₀R.trans hqR.le
  set w : V := y₀ - q₀
  have hw_ne : w ≠ 0 := fun h0 => hy₀ (sub_eq_zero.mp h0 ▸ hq₀)
  refine ⟨q₀, hq₀, hmin, hw_ne, fun q hq => ?_⟩
  have hinner_le : inner ℝ w (q - q₀) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hdiff_sq : ∀ t : ℝ, 0 < t → t < 1 →
        2 * inner ℝ w (q - q₀) ≤ t * ‖q - q₀‖ ^ 2 := by
      intro t ht0 ht1
      have hqt : (1 - t) • q₀ + t • q ∈ Q :=
        hQ_conv hq₀ hq (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hle : ‖w‖ ≤ ‖y₀ - ((1 - t) • q₀ + t • q)‖ := hmin _ hqt
      have hvec : y₀ - ((1 - t) • q₀ + t • q) = w - t • (q - q₀) := by
        simp only [w, sub_smul, one_smul, smul_sub]; abel
      rw [hvec] at hle
      have hsq : ‖w‖ ^ 2 ≤ ‖w - t • (q - q₀)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg (w - t • (q - q₀))]) hle
      rw [norm_sub_sq_real w (t • (q - q₀)), inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, mul_pow] at hsq
      have h2 : t * (2 * inner ℝ w (q - q₀)) ≤ t * (t * ‖q - q₀‖ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left h2 ht0
    set M : ℝ := ‖q - q₀‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min (1 / 2) (inner ℝ w (q - q₀) / M)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos hM_pos)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htM : t ≤ inner ℝ w (q - q₀) / M := min_le_right _ _
    have hbound := hdiff_sq t ht0 ht1
    have hmul : t * ‖q - q₀‖ ^ 2 ≤ inner ℝ w (q - q₀) := by
      calc t * ‖q - q₀‖ ^ 2 ≤ (inner ℝ w (q - q₀) / M) * M :=
            mul_le_mul htM (by simp [M]) (sq_nonneg _) (div_nonneg hpos.le hM_pos.le)
        _ = inner ℝ w (q - q₀) := div_mul_cancel₀ _ hM_pos.ne'
    linarith
  have hsub : inner ℝ w q - inner ℝ w q₀ = inner ℝ w (q - q₀) := by rw [inner_sub_right]
  have hwy : inner ℝ w y₀ - inner ℝ w q₀ = ‖w‖ ^ 2 := by
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
  linarith

theorem eq_of_supportFn_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {C₁ C₂ : Set V}
    (hC₁ : IsCompact C₁) (hC₁ne : C₁.Nonempty) (hC₁conv : Convex ℝ C₁)
    (hC₂ : IsCompact C₂) (hC₂ne : C₂.Nonempty) (hC₂conv : Convex ℝ C₂)
    (heq : ∀ u : V, supportFn C₁ u = supportFn C₂ u) :
    C₁ = C₂ := by
  have hsub : ∀ {A B : Set V}, IsCompact A → IsCompact B → B.Nonempty → Convex ℝ B →
      (∀ u : V, supportFn A u ≤ supportFn B u) → A ⊆ B := by
    intro A B hA hB hBne hBconv hle y₀ hy₀
    by_contra hnot
    obtain ⟨_, _, _, hw_ne, hsep⟩ :=
      lemma_separation_closest_point hBne hB.isClosed hBconv hnot
    set w := y₀ - _
    have h2 : supportFn B w ≤ inner ℝ y₀ w - ‖w‖ ^ 2 := by
      rw [supportFn_le_iff hB hBne]
      intro q hq
      rw [real_inner_comm w q, real_inner_comm w y₀]
      exact hsep q hq
    have h1 : inner ℝ y₀ w ≤ supportFn A w := inner_le_supportFn hA hy₀ w
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    linarith [hle w]
  exact subset_antisymm
    (hsub hC₁ hC₂ hC₂ne hC₂conv fun u => (heq u).le)
    (hsub hC₂ hC₁ hC₁ne hC₁conv fun u => (heq u).ge)

theorem lemma_supporting_hyperplane {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsConvexBody C) {x₀ : V}
    (hx₀ : x₀ ∈ frontier C) :
    ∃ n : V, ‖n‖ = 1 ∧ (∀ x ∈ C, inner ℝ n x ≤ inner ℝ n x₀) ∧
      inner ℝ n x₀ = supportFn C n := by
  have hx₀_C : x₀ ∈ C := (convexBody_frontier_eq hC ▸ hx₀).1
  have hx₀_not_int : x₀ ∉ interior C := hx₀.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.convex_interior isOpen_interior hx₀_not_int
  let v : V := (InnerProductSpace.toDual ℝ V).symm f
  have hv_apply : ∀ z : V, inner ℝ v z = f z := fun z => by simp [v]
  obtain ⟨p, hp⟩ := hC.interior_nonempty
  have hv_ne : v ≠ 0 := by
    intro h0
    have hlt := hf p hp
    rw [← hv_apply, ← hv_apply, h0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let n : V := ‖v‖⁻¹ • v
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hn_le : ∀ x ∈ C, inner ℝ n x ≤ inner ℝ n x₀ := by
    have h_on_int : ∀ x ∈ interior C, inner ℝ n x ≤ inner ℝ n x₀ := by
      intro x hx
      dsimp only [n]
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left (by rw [hv_apply, hv_apply]; exact (hf x hx).le)
        (inv_nonneg.mpr hnorm_pos.le)
    intro x hx
    rw [← convexBody_closure_interior hC] at hx
    exact le_on_closure h_on_int (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
      continuousOn_const hx
  refine ⟨n, hn_norm, hn_le, le_antisymm ?_ ?_⟩
  · rw [real_inner_comm]
    exact inner_le_supportFn hC.isCompact hx₀_C n
  · rw [supportFn_le_iff hC.isCompact hC.nonempty]
    intro x hx
    rw [real_inner_comm n x]
    exact hn_le x hx

def Prop215_i (K : Set R3) (m : ℕ) : Prop :=
  ∃ (lam : Fin m → ℝ) (v : Fin m → R3),
    (∀ i : Fin m, 0 < lam i ∧ lam i < 1) ∧
    K ⊆ ⋃ i : Fin m, posHomothet K (lam i) (v i)

def Prop215_ii (K : Set R3) (m : ℕ) : Prop :=
  ∃ (lam : ℝ), 0 < lam ∧ lam < 1 ∧
    ∃ (v : Fin m → R3), K ⊆ ⋃ i : Fin m, posHomothet K lam (v i)

def Prop215_iii (K : Set R3) (m : ℕ) : Prop :=
  ∃ (w : Fin m → R3), K ⊆ ⋃ i : Fin m, (fun x => x + w i) '' interior K

def Prop215_iv (K : Set R3) (m : ℕ) : Prop :=
  ∃ (u : Fin m → R3), IlluminatesBoundary K u

theorem coveredByHomothets_affine_image {K : Set R3} (M : R3 ≃L[ℝ] R3) (b : R3) {m : ℕ}
    (hcov : CoveredByHomothets K m) :
    CoveredByHomothets ((fun x => M x + b) '' K) m := by
  rcases hcov with ⟨hm, lam, v, hlam, hsub⟩
  refine ⟨hm, lam, fun i => M (v i) + (1 - lam i) • b, hlam, ?_⟩
  rintro _ ⟨x, hxK, rfl⟩
  have hmem := hsub hxK
  rw [mem_iUnion] at hmem ⊢
  obtain ⟨i, y, hyK, rfl⟩ := hmem
  refine ⟨i, M y + b, mem_image_of_mem _ hyK, ?_⟩
  dsimp only
  rw [smul_add, map_add, map_smul, sub_smul, one_smul]
  abel

theorem coveredByHomothets_affine_iff (K : Set R3) (M : R3 ≃L[ℝ] R3) (b : R3) (m : ℕ) :
    CoveredByHomothets ((fun x => M x + b) '' K) m ↔ CoveredByHomothets K m := by
  refine ⟨fun h => ?_, coveredByHomothets_affine_image M b⟩
  have hback := coveredByHomothets_affine_image M.symm (-M.symm b) h
  have himg : (fun y => M.symm y + -M.symm b) '' ((fun x => M x + b) '' K) = K := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have : M.symm (M z + b) + -M.symm b = z := by rw [map_add, M.symm_apply_apply]; abel
      rwa [this]
    · intro hx
      refine ⟨M x + b, ⟨x, hx, rfl⟩, ?_⟩
      rw [map_add, M.symm_apply_apply]; abel
  rwa [himg] at hback

theorem prop215_ii_affine_iff (K : Set R3) (M : R3 ≃L[ℝ] R3) (b : R3) (m : ℕ) :
    Prop215_ii ((fun x => M x + b) '' K) m ↔ Prop215_ii K m := by
  constructor
  · rintro ⟨lam, h0, h1, v, hcov⟩
    refine ⟨lam, h0, h1, fun i => M.symm (v i + (lam - 1) • b), ?_⟩
    intro x hxK
    have hmem := hcov (mem_image_of_mem (fun z => M z + b) hxK)
    rw [mem_iUnion] at hmem ⊢
    obtain ⟨i, _, ⟨y, hyK, rfl⟩, heq⟩ := hmem
    refine ⟨i, y, hyK, ?_⟩
    apply M.injective
    have hmap : M (lam • y + M.symm (v i + (lam - 1) • b)) = lam • M y + v i + (lam - 1) • b := by
      rw [map_add, map_smul, M.apply_symm_apply]; abel
    have h1' : lam • (M y + b) + v i = M x + b := heq
    rw [smul_add] at h1'
    rw [hmap, sub_smul, one_smul]
    calc lam • M y + v i + (lam • b - b)
        = (lam • M y + lam • b + v i) - b := by abel
      _ = (M x + b) - b := by rw [h1']
      _ = M x := by abel
  · rintro ⟨lam, h0, h1, v, hcov⟩
    refine ⟨lam, h0, h1, fun i => M (v i) + (1 - lam) • b, ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    have hmem := hcov hxK
    rw [mem_iUnion] at hmem ⊢
    obtain ⟨i, y, hyK, rfl⟩ := hmem
    refine ⟨i, M y + b, mem_image_of_mem _ hyK, ?_⟩
    dsimp only
    rw [smul_add, map_add, map_smul, sub_smul, one_smul]; abel

theorem fact_coveringNumber_affine_invariant (K : Set R3) (M : R3 ≃L[ℝ] R3) (b : R3) :
    coveringNumber ((fun x => M x + b) '' K) = coveringNumber K := by
  unfold coveringNumber
  congr 1
  ext m
  exact coveredByHomothets_affine_iff K M b m

def unitCube01 : Set R3 :=
  {x : R3 | ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1}

private def cubeCorner01 (ε : Fin 3 → Bool) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => if ε j then (1 : ℝ) else 0)

private lemma cubeCorner01_mem (ε : Fin 3 → Bool) : cubeCorner01 ε ∈ unitCube01 := by
  intro j
  change 0 ≤ (if ε j then (1 : ℝ) else 0) ∧ (if ε j then (1 : ℝ) else 0) ≤ 1
  cases ε j <;> norm_num

private def scaleHalfEquiv : R3 ≃L[ℝ] R3 :=
  (show R3 ≃ₗ[ℝ] R3 from
    { toFun := fun x => (1 / 2 : ℝ) • x
      map_add' := fun x y => smul_add (1 / 2 : ℝ) x y
      map_smul' := fun c x => by simp [smul_smul, mul_comm]
      invFun := fun y => (2 : ℝ) • y
      left_inv := fun x => by dsimp only; rw [smul_smul]; norm_num
      right_inv := fun y => by dsimp only; rw [smul_smul]; norm_num }).toContinuousLinearEquiv

lemma unitCube01_eq_affine_unitCube :
    unitCube01 =
      (fun x : R3 => scaleHalfEquiv x +
        WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ))) '' unitCube := by
  ext y
  simp only [unitCube01, unitCube, mem_ofPred_eq, mem_image]
  constructor
  · intro hy
    refine ⟨WithLp.toLp 2 (fun i : Fin 3 => 2 * y i - 1), ?_, ?_⟩
    · intro i
      have hyi := hy i
      change |2 * y i - 1| ≤ 1
      rw [abs_le]; constructor <;> linarith
    · ext i
      change (1 / 2 : ℝ) * (2 * y i - 1) + 1 / 2 = y i
      ring
  · rintro ⟨x, hx, rfl⟩ i
    have hxi := abs_le.mp (hx i)
    change 0 ≤ (1 / 2 : ℝ) * x i + 1 / 2 ∧ (1 / 2 : ℝ) * x i + 1 / 2 ≤ 1
    constructor <;> linarith

theorem unitCube01_covered_by_eight_uniform :
    Prop215_ii unitCube01 8 := by
  let e : (Fin 3 → Bool) ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨2 / 3, by norm_num, by norm_num, fun i => (1 / 3 : ℝ) • cubeCorner01 (e.symm i), ?_⟩
  intro x hx
  let b : Fin 3 → Bool := fun j => decide (1 / 2 ≤ x j)
  rw [mem_iUnion]
  refine ⟨e b, WithLp.toLp 2 (fun j : Fin 3 =>
    (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0))), ?_, ?_⟩
  · intro j
    have hxj := hx j
    change 0 ≤ (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0)) ∧
      (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0)) ≤ 1
    dsimp only [b]
    by_cases h : (1 / 2 : ℝ) ≤ x j
    · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]; constructor <;> linarith
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; constructor <;> linarith
  · ext j
    simp only [Equiv.symm_apply_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (2 / 3 : ℝ) * ((3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0))) +
      (1 / 3 : ℝ) * (if b j then 1 else 0) = x j
    ring

theorem unitCube01_not_covered_by_lt_eight {m : ℕ} (hm : m < 8) :
    ¬ CoveredByHomothets unitCube01 m := by
  rintro ⟨_, lam, v, hlam, hcov⟩
  have hchoice : ∀ b : Fin 3 → Bool, ∃ i : Fin m, cubeCorner01 b ∈ posHomothet unitCube01
    (lam i) (v i) :=
    fun b => mem_iUnion.mp (hcov (cubeCorner01_mem b))
  choose f hf using hchoice
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin 3 → Bool) := by
    simpa using hm
  obtain ⟨b₁, b₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hexj : ∃ j : Fin 3, b₁ j ≠ b₂ j := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j, hj⟩ := hexj
  let i : Fin m := f b₁
  obtain ⟨x₁, hx₁, hxeq₁⟩ := hf b₁
  obtain ⟨x₂, hx₂, hxeq₂⟩ := hfeq ▸ hf b₂
  have hdiff_lhs : |(cubeCorner01 b₁) j - (cubeCorner01 b₂) j| = 1 := by
    change |(if b₁ j then (1 : ℝ) else 0) - (if b₂ j then (1 : ℝ) else 0)| = 1
    cases hb₁ : b₁ j <;> cases hb₂ : b₂ j
    · exact absurd (hb₁.trans hb₂.symm) hj
    · norm_num
    · norm_num
    · exact absurd (hb₁.trans hb₂.symm) hj
  have hcoord₁ : lam i * x₁ j + v i j = (cubeCorner01 b₁) j := by
    simpa using congrArg (fun z : R3 => z j) hxeq₁
  have hcoord₂ : lam i * x₂ j + v i j = (cubeCorner01 b₂) j := by
    simpa using congrArg (fun z : R3 => z j) hxeq₂
  have hdiff_rhs : (cubeCorner01 b₁) j - (cubeCorner01 b₂) j = lam i * (x₁ j - x₂ j) := by linarith
  have hx_bound : |x₁ j - x₂ j| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx₁ j, hx₂ j]
  have hli := hlam i
  have hle : |(cubeCorner01 b₁) j - (cubeCorner01 b₂) j| ≤ lam i := by
    rw [hdiff_rhs, abs_mul, abs_of_pos hli.1]; nlinarith
  linarith

theorem obs_affineCube_coveringNumber_eq_eight {K : Set R3} (hK : IsAffineCube K) :
    IsConvexBody K ∧ coveringNumber K = 8 ∧ Prop215_ii K 8 := by
  obtain ⟨M, b, rfl⟩ := hK
  have hbody : IsConvexBody ((fun x => M x + b) '' unitCube) :=
    isConvexBody_unitCube.affine_image M b
  let c01 : R3 := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ))
  have h01_eq : unitCube01 = (fun x => scaleHalfEquiv x + c01) '' unitCube :=
    unitCube01_eq_affine_unitCube
  have hbody01 : IsConvexBody unitCube01 := by
    rw [h01_eq]; exact isConvexBody_unitCube.affine_image scaleHalfEquiv c01
  have hc01 : coveringNumber unitCube01 = 8 := by
    rw [coveringNumber_eq_iff hbody01]
    obtain ⟨lam, h0, h1, v, hcov⟩ := unitCube01_covered_by_eight_uniform
    exact ⟨⟨by omega, fun _ => lam, v, fun _ => ⟨h0, h1⟩, hcov⟩,
      fun m hm => unitCube01_not_covered_by_lt_eight hm⟩
  have hc_unit : coveringNumber unitCube = 8 := by
    have hinv := fact_coveringNumber_affine_invariant unitCube scaleHalfEquiv c01
    rw [← h01_eq, hc01] at hinv
    exact hinv.symm
  have hunif_unit : Prop215_ii unitCube 8 := by
    rw [← prop215_ii_affine_iff unitCube scaleHalfEquiv c01 8, ← h01_eq]
    exact unitCube01_covered_by_eight_uniform
  exact ⟨hbody,
    (fact_coveringNumber_affine_invariant unitCube M b).trans hc_unit,
    (prop215_ii_affine_iff unitCube M b 8).mpr hunif_unit⟩

end

end Hadwiger3D

end

/- AppendixA1 IlluminationEquiv -/
section

open Set Metric Filter
open scoped Topology Pointwise

namespace Hadwiger3D

noncomputable section

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcont_a : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hcont_s : Continuous (fun x => s.inf' hs (fun i => f i x)) :=
      ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    have heq : (fun x => (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) =
        fun x => min (f a x) (s.inf' hs (fun i => f i x)) := by
      ext x; rw [Finset.inf'_cons]
    rw [heq]
    exact hcont_a.min hcont_s

theorem prop215_i_iff_ii {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    Prop215_i K m ↔ Prop215_ii K m := by
  constructor
  · rintro ⟨lam_i, v, hlam_i, hcov⟩
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let lam : ℝ := (Finset.univ : Finset (Fin m)).sup' hne lam_i
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' hne lam_i
    have hlam0 : 0 < lam := by
      change lam = lam_i i_max at hi_max
      linarith [(hlam_i i_max).1]
    have hlam1 : lam < 1 := by
      change lam = lam_i i_max at hi_max
      linarith [(hlam_i i_max).2]
    obtain ⟨p, hpK⟩ := hK.nonempty
    refine ⟨lam, hlam0, hlam1, fun i => v i - (lam - lam_i i) • p, ?_⟩
    intro x hxK
    have hmem := hcov hxK
    rw [mem_iUnion] at hmem ⊢
    obtain ⟨i, y, hyK, rfl⟩ := hmem
    have hle : lam_i i ≤ lam := Finset.le_sup' lam_i (Finset.mem_univ i)
    let θ : ℝ := lam_i i / lam
    have hθ0 : 0 ≤ θ := div_nonneg (hlam_i i).1.le hlam0.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hlam0).mpr hle)
    have hqK : θ • y + (1 - θ) • p ∈ K := hK.convex hyK hpK hθ0 hθ1 (by ring)
    refine ⟨i, θ • y + (1 - θ) • p, hqK, ?_⟩
    dsimp only [θ]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hlam0.ne']
    have h1 : lam * (1 - lam_i i / lam) = lam - lam_i i := by field_simp
    rw [h1]
    abel
  · rintro ⟨lam, hlam0, hlam1, v, hcov⟩
    exact ⟨fun _ => lam, v, fun _ => ⟨hlam0, hlam1⟩, hcov⟩

theorem prop215_ii_imp_iii {K : Set R3} (hK : IsConvexBody K) {m : ℕ} :
    Prop215_ii K m → Prop215_iii K m := by
  rintro ⟨lam, hlam0, hlam1, v, hcov⟩
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  refine ⟨fun i => v i - (1 - lam) • p₀, ?_⟩
  intro x hxK
  have hmem := hcov hxK
  rw [mem_iUnion] at hmem ⊢
  obtain ⟨i, y, hyK, rfl⟩ := hmem
  have hint : (1 - (1 - lam)) • y + (1 - lam) • p₀ ∈ interior K :=
    convex_interior_segment_of_mem hK.convex hp₀ hyK (sub_pos.mpr hlam1) (by linarith)
  rw [sub_sub_cancel] at hint
  refine ⟨i, lam • y + (1 - lam) • p₀, hint, ?_⟩
  dsimp only
  abel

theorem prop215_iii_imp_ii {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    Prop215_iii K m → Prop215_ii K m := by
  rintro ⟨w, hcov⟩
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  let T : R3 ≃ₜ R3 := Homeomorph.addRight (-p₀)
  let K₀ : Set R3 := T '' K
  have hK₀ : IsConvexBody K₀ := by simpa [K₀, T] using hK.translate (-p₀)
  have hK₀_int : interior K₀ = T '' interior K := (T.image_interior K).symm
  have h0_int : (0 : R3) ∈ interior K₀ := by
    rw [hK₀_int]; exact ⟨p₀, hp₀, by simp [T]⟩
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f : R3 → ℝ := fun y =>
    (Finset.univ : Finset (Fin m)).inf' hne_fin (fun i => minkowskiGauge K₀ (y - w i))
  have hf_cont : Continuous f :=
    continuous_finset_inf' Finset.univ hne_fin _ fun i _ =>
      (convexBody_gauge_continuous hK₀ h0_int).comp (continuous_id.sub continuous_const)
  have hf_lt_one : ∀ y ∈ K₀, f y < 1 := by
    rintro y ⟨x, hxK, rfl⟩
    have hx_cov := hcov hxK
    rw [mem_iUnion] at hx_cov
    obtain ⟨i, z, hz_int, hzx⟩ := hx_cov
    have hmem : T x - w i ∈ interior K₀ := by
      rw [hK₀_int]
      refine ⟨z, hz_int, ?_⟩
      change z + -p₀ = (x + -p₀) - w i
      dsimp only at hzx
      rw [← hzx]; abel
    have hlt : minkowskiGauge K₀ (T x - w i) < 1 :=
      (mem_interior_iff_gauge_lt_one hK₀ h0_int _).mp hmem
    exact lt_of_le_of_lt
      (Finset.inf'_le (f := fun j => minkowskiGauge K₀ (T x - w j)) (Finset.mem_univ i)) hlt
  obtain ⟨y_max, hy_max_mem, hy_max⟩ :=
    hK₀.isCompact.exists_isMaxOn hK₀.nonempty hf_cont.continuousOn
  let lam : ℝ := max (1 / 2) (f y_max)
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlam1 : lam < 1 := max_lt (by norm_num) (hf_lt_one y_max hy_max_mem)
  refine ⟨lam, hlam0, hlam1, fun i => w i + (1 - lam) • p₀, ?_⟩
  intro x hxK
  have hyK₀ : T x ∈ K₀ := mem_image_of_mem T hxK
  have hfle : f (T x) ≤ lam := (hy_max hyK₀).trans (le_max_right _ _)
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne_fin (fun j => minkowskiGauge K₀ (T x - w j))
  have hgi : minkowskiGauge K₀ (T x - w i) ≤ lam := by
    change f (T x) = minkowskiGauge K₀ (T x - w i) at hi_eq
    linarith
  have hmem_lam : T x - w i ∈ lam • K₀ :=
    (mem_smul_iff_gauge_le hK₀ h0_int hlam0 _).mpr hgi
  rcases hmem_lam with ⟨y₀, ⟨q, hqK, rfl⟩, hy₀_eq⟩
  rw [mem_iUnion]
  refine ⟨i, q, hqK, ?_⟩
  have hmul : lam • (q + -p₀) = (x + -p₀) - w i := hy₀_eq
  rw [smul_add, smul_neg] at hmul
  dsimp only
  rw [sub_smul, one_smul]
  calc lam • q + (w i + (p₀ - lam • p₀))
      = (lam • q + -(lam • p₀)) + w i + p₀ := by abel
    _ = ((x + -p₀) - w i) + w i + p₀ := by rw [hmul]
    _ = x := by abel

theorem prop215_iii_imp_iv {K : Set R3} (hK : IsConvexBody K) {m : ℕ} :
    Prop215_iii K m → Prop215_iv K m := by
  classical
  rintro ⟨w, hcov⟩
  let u : Fin m → R3 := fun i => if w i ≠ 0 then -w i else stdBasisVec 0
  have hu_ne : ∀ i : Fin m, u i ≠ 0 := by
    intro i
    dsimp only [u]
    split_ifs with hwi
    · exact neg_ne_zero.mpr hwi
    · intro h0
      have h1 : ‖stdBasisVec 0‖ = 1 := norm_stdBasisVec 0
      rw [h0, norm_zero] at h1; norm_num at h1
  refine ⟨u, hu_ne, fun x hxfr => ?_⟩
  have hxK : x ∈ K := (convexBody_frontier_eq hK ▸ hxfr).1
  have hx_not_int : x ∉ interior K := hxfr.2
  have hmem := hcov hxK
  rw [mem_iUnion] at hmem
  obtain ⟨i, z, hz_int, hzx⟩ := hmem
  have hwi : w i ≠ 0 := by
    intro hw0
    dsimp only at hzx
    rw [hw0, add_zero] at hzx
    exact hx_not_int (hzx ▸ hz_int)
  refine ⟨i, hu_ne i, 1, zero_lt_one, ?_⟩
  have hui : u i = -w i := ite_eq_left hwi
  rw [hui, one_smul]
  have hxz : x + -w i = z := by
    dsimp only at hzx
    rw [← hzx]; abel
  rwa [hxz]

theorem prop215_iv_imp_iii {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    Prop215_iv K m → Prop215_iii K m := by
  rintro ⟨u, hillum⟩
  let U : Fin m → ℝ → Set R3 := fun i s => {x : R3 | x + s • u i ∈ interior K}
  have hU_open : ∀ (i : Fin m) (s : ℝ), IsOpen (U i s) := fun i s =>
    isOpen_interior.preimage (continuous_id.add continuous_const)
  have hU_mono : ∀ (i : Fin m) {s₁ s₂ : ℝ}, 0 < s₁ → s₁ ≤ s₂ →
      K ∩ U i s₂ ⊆ K ∩ U i s₁ := by
    intro i s₁ s₂ hs₁ hs₁₂ x ⟨hxK, hxU⟩
    refine ⟨hxK, ?_⟩
    have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
    let θ : ℝ := s₁ / s₂
    have hθ0 : 0 < θ := div_pos hs₁ hs₂
    have hθ1 : θ ≤ 1 := (div_le_one hs₂).mpr hs₁₂
    have hcombo : (1 - θ) • x + θ • (x + s₂ • u i) = x + s₁ • u i := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2; dsimp only [θ]; field_simp [hs₂.ne']
    change x + s₁ • u i ∈ interior K
    rw [← hcombo]
    exact convex_interior_segment_of_mem hK.convex hxU hxK hθ0 hθ1
  let V : ℕ → Set R3 := fun n => ⋃ i : Fin m, U i (1 / ((n : ℝ) + 1))
  have hV_open : ∀ n : ℕ, IsOpen (V n) := fun n => isOpen_iUnion fun i => hU_open i _
  have hW_mono : ∀ {n N : ℕ}, n ≤ N → K ∩ V n ⊆ K ∩ V N := by
    intro n N hnN x ⟨hxK, hxV⟩
    rw [mem_iUnion] at hxV
    obtain ⟨i, hxUi⟩ := hxV
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    have hle : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
    have hmem := hU_mono i hpos hle ⟨hxK, hxUi⟩
    exact ⟨hxK, mem_iUnion.mpr ⟨i, hmem.2⟩⟩
  have hcover : K ⊆ ⋃ n : ℕ, V n := by
    intro x hxK
    rw [mem_iUnion]
    by_cases hxint : x ∈ interior K
    · let i₀ : Fin m := ⟨0, hm⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖u i₀‖ / ρ)
      refine ⟨n, mem_iUnion.mpr ⟨i₀, ?_⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdist : dist (x + (1 / ((n : ℝ) + 1)) • u i₀) x < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hn_pos), one_div]
        have hlt : ‖u i₀‖ / ρ < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have hmul : ‖u i₀‖ < ((n : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hlt
        rw [inv_mul_lt_iff₀ hn_pos]; linarith
      exact interior_maximal hball isOpen_ball (Metric.mem_ball.mpr hdist)
    · have hxfr : x ∈ frontier K := by rw [convexBody_frontier_eq hK]; exact ⟨hxK, hxint⟩
      obtain ⟨i, _, t, ht, hxt⟩ := hillum.2 x hxfr
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
      refine ⟨n, mem_iUnion.mpr ⟨i, ?_⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hs_le_t : 1 / ((n : ℝ) + 1) ≤ t := by
        have h1 : 1 / t < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have h2 : 1 < ((n : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
        exact ((div_lt_iff₀ hn_pos).mpr (by linarith)).le
      exact (hU_mono i (by positivity) hs_le_t ⟨hxK, hxt⟩).2
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover V hV_open hcover
  let N : ℕ := s.sup id
  refine ⟨fun i => -((1 / ((N : ℝ) + 1)) • u i), ?_⟩
  intro x hxK
  have hx_union := hs hxK
  simp only [mem_iUnion, exists_prop] at hx_union
  obtain ⟨n, hns, hxn⟩ := hx_union
  have hxN : x ∈ (K ∩ V N) := hW_mono (Finset.le_sup (f := id) hns) ⟨hxK, hxn⟩
  rcases mem_iUnion.mp hxN.2 with ⟨i, hi⟩
  rw [mem_iUnion]
  refine ⟨i, x + (1 / ((N : ℝ) + 1)) • u i, hi, ?_⟩
  dsimp only; abel

theorem prop_equiv_illumination {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 1 ≤ m) :
    (Prop215_i K m ↔ Prop215_ii K m) ∧
    (Prop215_ii K m ↔ Prop215_iii K m) ∧
    (Prop215_iii K m ↔ Prop215_iv K m) ∧
    (Prop215_iv K m ↔ Prop215_ii K m) ∧
    (Prop215_iv K m ↔ CoveredByHomothets K m) := by
  have h12 := prop215_i_iff_ii hK hm
  have h23 : Prop215_ii K m ↔ Prop215_iii K m :=
    ⟨prop215_ii_imp_iii hK, prop215_iii_imp_ii hK hm⟩
  have h34 : Prop215_iii K m ↔ Prop215_iv K m :=
    ⟨prop215_iii_imp_iv hK, prop215_iv_imp_iii hK hm⟩
  have h42 : Prop215_iv K m ↔ Prop215_ii K m := h34.symm.trans h23.symm
  have hcov : CoveredByHomothets K m ↔ Prop215_i K m :=
    ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
  exact ⟨h12, h23, h34, h42, h42.trans (h12.symm.trans hcov.symm)⟩

end

end Hadwiger3D

end

/- Section3 1 CurveCovering -/
section

open Set Metric Filter Finset
open scoped Topology ENNReal Pointwise

namespace Hadwiger3D

noncomputable section

theorem exists_longest_parallel_chord {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) (d : R3) :
    let Δ := centralSymmetral K
    let ζ := (1 / 2 : ℝ) * minkowskiNorm Δ d
    ∃ u ∈ K, ∃ w ∈ K,
      0 ≤ ζ ∧
      d = ζ • (w - u) ∧
      (d = 0 → u = 0 ∧ w = 0 ∧ ζ = 0) ∧
      (d ≠ 0 →
        (1 / 2 : ℝ) • (w - u) ∈ frontier Δ ∧
        minkowskiNorm Δ (w - u) = 2 ∧
        ζ = minkowskiNorm Δ d / minkowskiNorm Δ (w - u) ∧
        ∀ u' ∈ K, ∀ w' ∈ K, ∀ s : ℝ, 0 ≤ s → w' - u' = s • d → ‖w' - u'‖ ≤ ‖w - u‖) := by
  dsimp only
  set Δ : Set R3 := centralSymmetral K
  have hΔ : IsConvexBody Δ := centralSymmetral_isConvexBody hK
  have hΔ0 : (0 : R3) ∈ interior Δ := zero_mem_interior_centralSymmetral hK
  have h0K : (0 : R3) ∈ K := interior_subset h0
  by_cases hd0 : d = 0
  · refine ⟨0, h0K, 0, h0K, by simp [hd0], by simp [hd0],
      fun _ => ⟨rfl, rfl, by simp [hd0]⟩, fun hne => (hne hd0).elim⟩
  · have hnd_pos : 0 < minkowskiNorm Δ d := gauge_pos_of_ne_zero hΔ hΔ0 hd0
    let z : R3 := (minkowskiNorm Δ d)⁻¹ • d
    have hz_gauge : minkowskiNorm Δ z = 1 := by
      dsimp only [z]
      unfold minkowskiNorm
      rw [convexBody_gauge_smul_of_nonneg Δ
          (inv_nonneg.mpr (by unfold minkowskiNorm at hnd_pos; exact hnd_pos.le)),
        inv_mul_cancel₀ (by unfold minkowskiNorm at hnd_pos; exact hnd_pos.ne')]
    have hz_fr : z ∈ frontier Δ := (mem_frontier_iff_gauge_eq_one hΔ hΔ0 z).mpr hz_gauge
    have hz_mem : z ∈ Δ := (convexBody_frontier_eq hΔ ▸ hz_fr).1
    rcases hz_mem with ⟨w, hwK, u, huK, hzwu⟩
    have hhalf_wu : (1 / 2 : ℝ) • (w - u) = z := hzwu.symm
    have hwu_eq : w - u = (2 : ℝ) • z := by
      calc w - u = (2 : ℝ) • ((1 / 2 : ℝ) • (w - u)) := by rw [smul_smul]; norm_num
        _ = (2 : ℝ) • z := by rw [hhalf_wu]
    have hwu_normΔ : minkowskiNorm Δ (w - u) = 2 := by
      rw [hwu_eq]
      unfold minkowskiNorm at hz_gauge ⊢
      rw [convexBody_gauge_smul_of_nonneg Δ two_pos.le, hz_gauge, mul_one]
    refine ⟨u, huK, w, hwK, mul_nonneg (by norm_num) (gauge_nonneg _), ?_,
      fun h => (hd0 h).elim, fun _ => ⟨?_, hwu_normΔ, ?_, ?_⟩⟩
    · rw [hwu_eq]
      dsimp only [z]
      rw [smul_smul, smul_smul]
      have h1 : (1 / 2 : ℝ) * minkowskiNorm Δ d * 2 * (minkowskiNorm Δ d)⁻¹ = 1 := by
        have hne := hnd_pos.ne'
        field_simp
      rw [h1, one_smul]
    · rwa [hhalf_wu]
    · rw [hwu_normΔ]; ring
    · intro u' hu' w' hw' s hs hpar
      have hhalf' : (1 / 2 : ℝ) • (w' - u') ∈ Δ := ⟨w', hw', u', hu', rfl⟩
      have hg_le : minkowskiNorm Δ ((1 / 2 : ℝ) • (w' - u')) ≤ 1 :=
        (mem_iff_gauge_le_one hΔ hΔ0 _).mp hhalf'
      rw [hpar, smul_smul] at hg_le
      unfold minkowskiNorm at hg_le hnd_pos
      rw [convexBody_gauge_smul_of_nonneg Δ (mul_nonneg (by norm_num) hs)] at hg_le
      have hs_le : s ≤ 2 * (minkowskiNorm Δ d)⁻¹ := by
        unfold minkowskiNorm
        have h1 : s * gauge Δ d ≤ 2 := by linarith
        exact (le_div_iff₀ hnd_pos).mpr h1 |> fun h => by simpa [div_eq_mul_inv] using h
      rw [hpar, hwu_eq]
      dsimp only [z]
      unfold minkowskiNorm
      rw [smul_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hs, abs_of_pos (mul_pos two_pos (inv_pos.mpr hnd_pos))]
      exact mul_le_mul_of_nonneg_right hs_le (norm_nonneg d)

private lemma sum_smul_mem_zeta_and_lam_smul {K : Set R3} (hK_conv : Convex ℝ K)
    (h0K : (0 : R3) ∈ K) {N : ℕ} {z : Fin N → R3} (hz : ∀ r : Fin N, z r ∈ K)
    {ζ : Fin N → ℝ} (hζ : ∀ r : Fin N, 0 ≤ ζ r)
    {lam0 : ℝ} (hlam0_pos : 0 < lam0) (hsum_le : ∑ r : Fin N, ζ r ≤ lam0) :
    (∑ r : Fin N, ζ r • z r ∈ (∑ r : Fin N, ζ r) • K) ∧
    ((∑ r : Fin N, ζ r) • K ⊆ lam0 • K) := by
  set S : ℝ := ∑ r : Fin N, ζ r
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun r _ => hζ r
  refine ⟨?_, ?_⟩
  · by_cases hS0 : S = 0
    · have hall0 : ∀ r : Fin N, ζ r = 0 := fun r =>
        le_antisymm
          (by
            have hle := Finset.single_le_sum (fun i _ => hζ i) (Finset.mem_univ r)
            linarith)
          (hζ r)
      have hsum0 : ∑ r : Fin N, ζ r • z r = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hall0 r, zero_smul]
      rw [hsum0, hS0]
      exact ⟨0, h0K, zero_smul ℝ (0 : R3)⟩
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      let w : Fin N → ℝ := fun r => ζ r / S
      have hw_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w r :=
        fun r _ => div_nonneg (hζ r) hS_pos.le
      have hw_sum : ∑ r : Fin N, w r = 1 := by
        dsimp only [w]
        rw [← Finset.sum_div, div_self hS_pos.ne']
      have hcomb_K : ∑ r : Fin N, w r • z r ∈ K :=
        hK_conv.sum_mem hw_nonneg hw_sum fun r _ => hz r
      refine ⟨∑ r : Fin N, w r • z r, hcomb_K, ?_⟩
      dsimp only
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [w]
      rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
  · rintro _ ⟨q, hqK, rfl⟩
    let θ : ℝ := S / lam0
    have hθ0 : 0 ≤ θ := div_nonneg hS_nonneg hlam0_pos.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hlam0_pos).mpr hsum_le)
    have hq' : θ • q + (1 - θ) • (0 : R3) ∈ K :=
      hK_conv hqK h0K hθ0 hθ1 (by ring)
    rw [smul_zero, add_zero] at hq'
    refine ⟨θ • q, hq', ?_⟩
    dsimp only [θ]
    rw [smul_smul, mul_div_cancel₀ _ hlam0_pos.ne']

private lemma fin_telescoping_prefix {N : ℕ} (x : Fin (N + 1) → R3) (j : Fin (N + 1)) :
    x j = x 0 + ∑ r : Fin N, if r.val < j.val then x r.succ - x r.castSucc else 0 := by
  induction j using Fin.induction with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : (∑ r : Fin N, if r.val < k.succ.val then x r.succ - x r.castSucc else 0) =
        (∑ r : Fin N, if r.val < k.val then x r.succ - x r.castSucc else 0) +
          (x k.succ - x k.castSucc) := by
      have hterm : ∀ r : Fin N,
          (if r.val < k.succ.val then x r.succ - x r.castSucc else 0) =
            (if r.val < k.val then x r.succ - x r.castSucc else 0) +
              (if r = k then x r.succ - x r.castSucc else 0) := by
        intro r
        by_cases hrk : r = k
        · subst hrk
          simp [Fin.val_succ]
        · have hne_val : r.val ≠ k.val := fun h => hrk (Fin.ext h)
          have hiff : (r.val < k.succ.val) ↔ (r.val < k.val) := by
            simp only [Fin.val_succ]; omega
          rw [ite_eq_right hrk, add_zero]
          by_cases hlt : r.val < k.val
          · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt]
          · rw [ite_eq_right (mt hiff.mp hlt), ite_eq_right hlt]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [hrk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have ih' : x k.castSucc =
        x 0 + ∑ r : Fin N, if r.val < k.val then x r.succ - x r.castSucc else 0 := ih
    rw [hsplit, ← add_assoc, ← ih']
    abel

private lemma exists_nearest_uniform_grid_point {α β : ℝ} (hαβ : α < β) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    let tGrid : Fin (N + 1) → ℝ := fun j => α + (j.val : ℝ) / (N : ℝ) * (β - α)
    ∃ j : Fin (N + 1), tGrid j ∈ Set.Icc α β ∧ |tGrid j - t| ≤ (β - α) / (N : ℝ) := by
  intro tGrid
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hba_pos : 0 < β - α := sub_pos.mpr hαβ
  have htGrid_mem : ∀ j : Fin (N + 1), tGrid j ∈ Set.Icc α β := by
    intro j
    have hj_le : (j.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hdiv0 : 0 ≤ (j.val : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hdiv1 : (j.val : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hj_le
    dsimp only [tGrid]
    exact ⟨by nlinarith, by nlinarith⟩
  by_cases htb : t = β
  · refine ⟨Fin.last N, htGrid_mem (Fin.last N), ?_⟩
    have hlast_eq : tGrid (Fin.last N) = β := by
      dsimp only [tGrid]
      rw [Fin.val_last, div_self hN_pos.ne', one_mul, add_sub_cancel]
    rw [hlast_eq, htb, sub_self, abs_zero]
    exact div_nonneg hba_pos.le hN_pos.le
  · have ht_lt : t < β := lt_of_le_of_ne ht.2 htb
    let s : ℝ := (t - α) / (β - α) * (N : ℝ)
    have hs_nonneg : 0 ≤ s :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hba_pos.le) hN_pos.le
    have hs_lt_N : s < (N : ℝ) := by
      dsimp only [s]
      have hlt1 : (t - α) / (β - α) < 1 := (div_lt_one hba_pos).mpr (by linarith)
      nlinarith
    let m : ℕ := ⌊s⌋₊
    have hm_le : (m : ℝ) ≤ s := Nat.floor_le hs_nonneg
    have hs_lt_m1 : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
    have hm_lt_N : m < N := by
      exact_mod_cast lt_of_le_of_lt hm_le hs_lt_N
    let j : Fin (N + 1) := ⟨m, by omega⟩
    refine ⟨j, htGrid_mem j, ?_⟩
    have hlo : tGrid j ≤ t := by
      dsimp only [tGrid, j]
      have h1 : (m : ℝ) / (N : ℝ) * (β - α) ≤ t - α := by
        have h2 : (m : ℝ) ≤ (t - α) / (β - α) * (N : ℝ) := hm_le
        have h3 := (div_le_iff₀ hN_pos).mpr h2
        have h4 := (le_div_iff₀ hba_pos).mp h3
        linarith
      linarith
    have hhi : t - tGrid j ≤ (β - α) / (N : ℝ) := by
      dsimp only [tGrid, j]
      have h1 : (t - α) / (β - α) * (N : ℝ) < (m : ℝ) + 1 := hs_lt_m1
      have h2 : (t - α) / (β - α) < ((m : ℝ) + 1) / (N : ℝ) := ( lt_div_iff₀ hN_pos ).mpr h1
      have h3 : t - α < ((m : ℝ) + 1) / (N : ℝ) * (β - α) := (div_lt_iff₀ hba_pos).mp h2
      have h4 : ((m : ℝ) + 1) / (N : ℝ) * (β - α) =
          (m : ℝ) / (N : ℝ) * (β - α) + (β - α) / (N : ℝ) := by ring
      linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact hhi

theorem lemma_curve_covering_short {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K)
    {α β : ℝ} (hαβ : α < β)
    {γ : ℝ → R3} (hγ : ContinuousOn γ (Set.Icc α β))
    (hlen : cLength (centralSymmetral K) γ α β < 2) :
    let Δ := centralSymmetral K
    let lam0 : ℝ := max ((1 / 2 : ℝ) * (cLength Δ γ α β).toReal) (1 / 2)
    lam0 ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
    ∃ v : R3,
      γ '' Set.Icc α β ⊆ posHomothet K lam0 v ∧
      (γ '' Set.Icc α β ⊆ frontier K →
        v ≠ 0 ∧ ∀ x ∈ γ '' Set.Icc α β, IlluminatesPoint K (-v) x) := by
  dsimp only
  set Δ : Set R3 := centralSymmetral K
  set L : ℝ := (cLength Δ γ α β).toReal
  set lam0 : ℝ := max ((1 / 2 : ℝ) * L) (1 / 2)
  have hfin : cLength Δ γ α β ≠ ⊤ := ne_top_of_lt (hlen.trans (by norm_num : (2 : ℝ≥0∞) < ⊤))
  have hL_eq : ENNReal.ofReal L = cLength Δ γ α β := ENNReal.ofReal_toReal hfin
  have hL_lt2 : L < 2 := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [← hL_eq, h2] at hlen
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlen
  have hlam0_ge : (1 / 2 : ℝ) ≤ lam0 := le_max_right _ _
  have hlam0_lt1 : lam0 < 1 := max_lt (by linarith) (by norm_num)
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le (by norm_num) hlam0_ge
  have hhalfL_le : (1 / 2 : ℝ) * L ≤ lam0 := le_max_left _ _
  have h0K : (0 : R3) ∈ K := interior_subset h0
  have hpoly : ∀ (N : ℕ) (hN : 1 ≤ N),
      let tGrid : Fin (N + 1) → ℝ := fun j => α + (j.val : ℝ) / (N : ℝ) * (β - α)
      ∃ v_N : R3,
        v_N ∈ (fun q => γ α - lam0 • q) '' K ∧
        (∀ j : Fin (N + 1), γ (tGrid j) - v_N ∈ lam0 • K) ∧
        (∀ r : Fin N, segment ℝ (γ (tGrid r.castSucc)) (γ (tGrid r.succ)) ⊆
          posHomothet K lam0 v_N) := by
    intro N hN tGrid
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hba_pos : 0 < β - α := sub_pos.mpr hαβ
    have ht_strict : StrictMono tGrid := by
      intro i j hij
      dsimp only [tGrid]
      have hij_r : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      have hdiv_lt : (i.val : ℝ) / (N : ℝ) < (j.val : ℝ) / (N : ℝ) :=
        div_lt_div_of_pos_right hij_r hN_pos
      nlinarith
    have ht0 : tGrid 0 = α := by simp [tGrid]
    have htlast : tGrid (Fin.last N) = β := by
      dsimp only [tGrid]
      rw [Fin.val_last, div_self hN_pos.ne', one_mul, add_sub_cancel]
    let P_N : StrictPartition α β := ⟨N, hN, tGrid, ht_strict, ht0, htlast⟩
    let x : Fin (N + 1) → R3 := fun j => γ (tGrid j)
    let d : Fin N → R3 := fun r => x r.succ - x r.castSucc
    let ζ : Fin N → ℝ := fun r => (1 / 2 : ℝ) * minkowskiNorm Δ (d r)
    have hchord_ex : ∀ r : Fin N, ∃ u ∈ K, ∃ w ∈ K, 0 ≤ ζ r ∧ d r = ζ r • (w - u) := by
      intro r
      obtain ⟨u, hu, w, hw, hζr, hdr, _, _⟩ := exists_longest_parallel_chord hK h0 (d r)
      exact ⟨u, hu, w, hw, hζr, hdr⟩
    choose u huK w hwK hζ_nonneg hd_eq using hchord_ex
    have hsum_d_le_L : ∑ r : Fin N, minkowskiNorm Δ (d r) ≤ L := by
      have hle_iSup : ∑ r : Fin N, ENNReal.ofReal (minkowskiNorm Δ (d r)) ≤ cLength Δ γ α β :=
        le_iSup (fun Q : StrictPartition α β =>
          ∑ r : Fin Q.N, ENNReal.ofReal (minkowskiNorm Δ (γ (Q.t r.succ) - γ (Q.t r.castSucc)))) P_N
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => gauge_nonneg _)] at hle_iSup
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle_iSup
    have hζ_sum_le : ∑ r : Fin N, ζ r ≤ lam0 := by
      have h1 : ∑ r : Fin N, ζ r = (1 / 2 : ℝ) * ∑ r : Fin N, minkowskiNorm Δ (d r) := by
        dsimp only [ζ]; rw [← Finset.mul_sum]
      linarith
    let v_N : R3 := x 0 - ∑ r : Fin N, ζ r • u r
    have hv_N_mem : v_N ∈ (fun q => γ α - lam0 • q) '' K := by
      obtain ⟨h_in_zeta, h_sub_lam⟩ :=
        sum_smul_mem_zeta_and_lam_smul hK.convex h0K huK hζ_nonneg hlam0_pos hζ_sum_le
      rcases h_sub_lam h_in_zeta with ⟨q, hqK, hq_eq⟩
      refine ⟨q, hqK, ?_⟩
      have hx0_eq : x 0 = γ α := by simp [x, ht0]
      dsimp only [v_N]
      rw [hx0_eq, ← hq_eq]
    have hxj_mem : ∀ j : Fin (N + 1), x j - v_N ∈ lam0 • K := by
      intro j
      let p : Fin N → R3 := fun r => if r.val < j.val then w r else u r
      have hpK : ∀ r : Fin N, p r ∈ K := fun r => by
        dsimp only [p]; split_ifs; exacts [hwK r, huK r]
      have htele : x j - v_N = ∑ r : Fin N, ζ r • p r := by
        have hx_tele := fin_telescoping_prefix x j
        dsimp only [v_N]
        rw [hx_tele]
        have hrew : (x 0 + ∑ r : Fin N, if r.val < j.val then x r.succ - x r.castSucc else 0) -
            (x 0 - ∑ r : Fin N, ζ r • u r) =
            ∑ r : Fin N, ((if r.val < j.val then d r else 0) + ζ r • u r) := by
          have hcancel : (x 0 + ∑ r : Fin N, if r.val < j.val then x r.succ - x r.castSucc else 0) -
              (x 0 - ∑ r : Fin N, ζ r • u r) =
              (∑ r : Fin N, if r.val < j.val then d r else 0) + ∑ r : Fin N, ζ r • u r := by
            dsimp only [d]; abel
          rw [hcancel, ← Finset.sum_add_distrib]
        rw [hrew]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [p]
        split_ifs with hrj
        · rw [hd_eq r, smul_sub, sub_add_cancel]
        · rw [zero_add]
      rw [htele]
      obtain ⟨h_in_zeta, h_sub_lam⟩ :=
        sum_smul_mem_zeta_and_lam_smul hK.convex h0K hpK hζ_nonneg hlam0_pos hζ_sum_le
      exact h_sub_lam h_in_zeta
    have hpos_conv : Convex ℝ (posHomothet K lam0 v_N) := by
      have hlin : Convex ℝ (lam0 • K) := hK.convex.smul lam0
      have heq : posHomothet K lam0 v_N = (fun z => z + v_N) '' (lam0 • K) := by
        ext z; simp only [posHomothet, Set.mem_image]
        exact ⟨fun ⟨q, hq, h⟩ => ⟨lam0 • q, ⟨q, hq, rfl⟩, h⟩,
          fun ⟨_, ⟨q, hq, rfl⟩, h⟩ => ⟨q, hq, h⟩⟩
      rw [heq]
      simpa [add_comm] using hlin.translate v_N
    have hseg_sub : ∀ r : Fin N, segment ℝ (x r.castSucc) (x r.succ) ⊆ posHomothet K lam0 v_N := by
      intro r
      have hvert : ∀ j : Fin (N + 1), x j ∈ posHomothet K lam0 v_N := fun j => by
        rcases hxj_mem j with ⟨q, hqK, hq_eq⟩
        refine ⟨q, hqK, ?_⟩
        dsimp only at hq_eq ⊢
        rw [hq_eq]; abel
      exact hpos_conv.segment_subset (hvert r.castSucc) (hvert r.succ)
    exact ⟨v_N, hv_N_mem, hxj_mem, hseg_sub⟩
  choose vSeq hvSeq_mem hvSeq_grid _ using fun n : ℕ => hpoly (n + 1) (Nat.succ_pos n)
  let S₀ : Set R3 := (fun q => γ α - lam0 • q) '' K
  have hS₀_comp : IsCompact S₀ :=
    hK.isCompact.image (continuous_const.sub
      (((continuous_const : Continuous fun _ : R3 => lam0)).smul continuous_id))
  obtain ⟨v, _, φ, hφ_mono, hv_tend⟩ := hS₀_comp.tendsto_subseq hvSeq_mem
  have hlamK_closed : IsClosed (lam0 • K) := by
    have hcomp : IsCompact ((fun q : R3 => lam0 • q) '' K) :=
      hK.isCompact.image (((continuous_const : Continuous fun _ : R3 => lam0)).smul continuous_id)
    have heq : (fun q : R3 => lam0 • q) '' K = lam0 • K := rfl
    rw [heq] at hcomp
    exact hcomp.isClosed
  have hcover_curve : γ '' Set.Icc α β ⊆ posHomothet K lam0 v := by
    rintro _ ⟨t, ht, rfl⟩
    let N_k : ℕ → ℕ := fun k => φ k + 1
    let tGrid_k : (k : ℕ) → Fin (N_k k + 1) → ℝ :=
      fun k j => α + (j.val : ℝ) / (N_k k : ℝ) * (β - α)
    have hgrid_near : ∀ k : ℕ, ∃ j : Fin (N_k k + 1),
        tGrid_k k j ∈ Set.Icc α β ∧ |tGrid_k k j - t| ≤ (β - α) / (N_k k : ℝ) :=
      fun k => exists_nearest_uniform_grid_point hαβ (Nat.succ_pos (φ k)) ht
    choose j_k hj_mem hj_dist using hgrid_near
    have hmesh_tend : Tendsto (fun k : ℕ => (β - α) / (N_k k : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ => (β - α) * ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using h1.const_mul (β - α)
      refine squeeze_zero (fun k => div_nonneg (sub_pos.mpr hαβ).le (by positivity))
        (fun k => ?_) h2
      have hφ_ge : (k : ℝ) + 1 ≤ (N_k k : ℝ) := by
        dsimp only [N_k]; push_cast
        linarith [show (k : ℝ) ≤ (φ k : ℝ) from Nat.cast_le.mpr (hφ_mono.id_le k)]
      calc (β - α) / (N_k k : ℝ)
          ≤ (β - α) / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_left (sub_pos.mpr hαβ).le (by positivity) hφ_ge
        _ = (β - α) * (1 / ((k : ℝ) + 1)) := by ring
    have ht_tend : Tendsto (fun k : ℕ => tGrid_k k (j_k k)) atTop (𝓝 t) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hmesh_tend.eventually (gt_mem_nhds hε)] with k hk
      rw [Real.dist_eq]
      exact (hj_dist k).trans_lt hk
    have hγ_tend : Tendsto (fun k : ℕ => γ (tGrid_k k (j_k k))) atTop (𝓝 (γ t)) :=
      (hγ.continuousWithinAt ht).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend
          (Eventually.of_forall hj_mem))
    have hdiff_tend : Tendsto (fun k : ℕ => γ (tGrid_k k (j_k k)) - vSeq (φ k))
        atTop (𝓝 (γ t - v)) :=
      hγ_tend.sub hv_tend
    have hmem_lamK : γ t - v ∈ lam0 • K :=
      hlamK_closed.mem_of_tendsto hdiff_tend
        (Eventually.of_forall fun k => hvSeq_grid (φ k) (j_k k))
    rcases hmem_lamK with ⟨q, hqK, hq_eq⟩
    refine ⟨q, hqK, ?_⟩
    dsimp only at hq_eq ⊢
    rw [hq_eq]; abel
  refine ⟨⟨hlam0_ge, hlam0_lt1⟩, v, hcover_curve, fun hγ_fr => ?_⟩
  have hlamK_sub_int : lam0 • K ⊆ interior K := by
    rintro _ ⟨q, hqK, rfl⟩
    have hcomb := convex_interior_segment_of_mem hK.convex h0 hqK
      (sub_pos.mpr hlam0_lt1) (by linarith : 1 - lam0 ≤ 1)
    simpa [sub_sub_cancel] using hcomb
  have hsub_int : ∀ x ∈ γ '' Set.Icc α β, x - v ∈ interior K := by
    intro x hx
    rcases hcover_curve hx with ⟨q, hqK, hq_eq⟩
    dsimp only at hq_eq
    have hxv : x - v = lam0 • q := by rw [← hq_eq]; abel
    rw [hxv]
    exact hlamK_sub_int ⟨q, hqK, rfl⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hα_mem : γ α ∈ γ '' Set.Icc α β := ⟨α, ⟨le_rfl, hαβ.le⟩, rfl⟩
    have hα_fr : γ α ∈ frontier K := hγ_fr hα_mem
    have hα_int : γ α - v ∈ interior K := hsub_int (γ α) hα_mem
    rw [hv0, sub_zero] at hα_int
    exact hα_fr.2 hα_int
  refine ⟨hv_ne, fun x hx => ⟨neg_ne_zero.mpr hv_ne, 1, zero_lt_one, ?_⟩⟩
  rw [one_smul, ← sub_eq_add_neg]
  exact hsub_int x hx

end

end Hadwiger3D

end

/- Section3 2 ShadowBoundary -/
section

open Set Metric Filter Finset
open scoped Topology ENNReal Pointwise

namespace Hadwiger3D

noncomputable section

def projPlane (K : Set R3) (ξ : R3) : Set (Perp ξ) :=
  piW ξ '' K

lemma piW_self (ξ : R3) : piW ξ ξ = 0 := by
  apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
  intro x hx
  rw [real_inner_comm]
  exact hx ξ (Submodule.subset_span (mem_singleton ξ))

lemma piW_of_mem_perp {ξ : R3} (z : Perp ξ) : piW ξ (z : R3) = z :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z

lemma piW_eq_iff_sub_smul (ξ : S2) (x y : R3) :
    piW ξ.1 x = piW ξ.1 y ↔ ∃ s : ℝ, x - y = s • ξ.1 := by
  have hξ_norm : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  constructor
  · intro h
    have hcoe : (piW ξ.1 x : R3) = (piW ξ.1 y : R3) := congrArg Subtype.val h
    rw [piW_coe_eq_sub_inner hξ_norm x, piW_coe_eq_sub_inner hξ_norm y] at hcoe
    refine ⟨inner ℝ (x - y) ξ.1, ?_⟩
    rw [inner_sub_left, sub_smul]
    calc x - y = (x - inner ℝ x ξ.1 • ξ.1) - (y - inner ℝ y ξ.1 • ξ.1) +
          (inner ℝ x ξ.1 • ξ.1 - inner ℝ y ξ.1 • ξ.1) := by abel
      _ = 0 + (inner ℝ x ξ.1 • ξ.1 - inner ℝ y ξ.1 • ξ.1) := by rw [sub_eq_zero.mpr hcoe]
      _ = inner ℝ x ξ.1 • ξ.1 - inner ℝ y ξ.1 • ξ.1 := zero_add _
  · rintro ⟨s, hs⟩
    have hsub : piW ξ.1 (x - y) = 0 := by rw [hs, map_smul, piW_self, smul_zero]
    rw [map_sub] at hsub
    exact sub_eq_zero.mp hsub

lemma ball_subset_piW_image_ball (ξ p : R3) {r : ℝ} :
    Metric.ball (piW ξ p) r ⊆ piW ξ '' Metric.ball p r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let q : R3 := p + ((z - piW ξ p : Perp ξ) : R3)
  refine ⟨q, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p = ((z - piW ξ p : Perp ξ) : R3) := by simp [q]
    rw [hsub]; simpa using hz
  · simp [q, piW_of_mem_perp]

lemma isOpen_piW_image (ξ : R3) {U : Set R3} (hU : IsOpen U) : IsOpen (piW ξ '' U) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨p, hpU, rfl⟩
  rcases Metric.isOpen_iff.mp hU p hpU with ⟨r, hr, hball⟩
  exact ⟨r, hr, (ball_subset_piW_image_ball ξ p).trans (image_mono hball)⟩

theorem piW_image_interior_eq {K : Set R3} (hK : IsConvexBody K) (ξ : S2) :
    piW ξ.1 '' interior K = interior (projPlane K ξ.1) := by
  apply Set.Subset.antisymm
  · exact interior_maximal (image_mono interior_subset) (isOpen_piW_image ξ.1 isOpen_interior)
  · intro z hz_int
    obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
    let z₀ : Perp ξ.1 := piW ξ.1 p₀
    by_cases hzz₀ : z = z₀
    · exact ⟨p₀, hp₀, hzz₀.symm⟩
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
      have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz₀)
      let δ : ℝ := r / (2 * ‖z - z₀‖)
      have hδ : 0 < δ := div_pos hr (by positivity)
      let z' : Perp ξ.1 := z + δ • (z - z₀)
      have hz'_D : z' ∈ projPlane K ξ.1 := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z' - z = δ • (z - z₀) := by simp [z']
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        dsimp only [δ]
        have hne : ‖z - z₀‖ ≠ 0 := hpos.ne'
        field_simp; linarith
      rcases hz'_D with ⟨y', hy'K, hy'eq⟩
      have hden : 0 < 1 + δ := by linarith
      let t : ℝ := δ / (1 + δ)
      have ht0 : 0 < t := div_pos hδ hden
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      let p : R3 := (1 - t) • y' + t • p₀
      have hp_int : p ∈ interior K :=
        convex_interior_segment_of_mem hK.convex hp₀ hy'K ht0 ht1
      refine ⟨p, hp_int, ?_⟩
      dsimp only [p]
      rw [map_add, map_smul, map_smul, hy'eq]
      have h1mt : 1 - t = 1 / (1 + δ) := by dsimp only [t]; field_simp; ring
      rw [h1mt]
      dsimp only [z', z₀, t]
      rw [smul_add, smul_smul, smul_sub]
      have hc1 : (1 / (1 + δ)) * δ = δ / (1 + δ) := by ring
      have hc2 : 1 / (1 + δ) + δ / (1 + δ) = 1 := by field_simp
      rw [hc1]
      calc (1 / (1 + δ)) • z + ((δ / (1 + δ)) • z - (δ / (1 + δ)) • piW ξ.1 p₀) +
            (δ / (1 + δ)) • piW ξ.1 p₀
          = (1 / (1 + δ) + δ / (1 + δ)) • z := by rw [add_smul]; abel
        _ = z := by rw [hc2, one_smul]

theorem projPlane_isConvexBody {K : Set R3} (hK : IsConvexBody K) (ξ : S2) :
    IsConvexBody (projPlane K ξ.1) ∧ Module.finrank ℝ (Perp ξ.1) = 2 := by
  refine ⟨⟨hK.isCompact.image (piW ξ.1).continuous,
    hK.convex.linear_image (piW ξ.1).toLinearMap, ?_⟩, finrank_perp_eq_two ξ⟩
  rw [← piW_image_interior_eq hK ξ]
  exact hK.interior_nonempty.image (piW ξ.1)

theorem shadowBoundary_eq_frontier_inter_preimage {K : Set R3} (hK : IsConvexBody K) (ξ : S2) :
    shadowBoundary K ξ.1 = frontier K ∩ (piW ξ.1) ⁻¹' frontier (projPlane K ξ.1) := by
  have hD := (projPlane_isConvexBody hK ξ).1
  ext x
  simp only [shadowBoundary, mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  refine and_congr_right fun hxfr => ?_
  have hxK : x ∈ K := (convexBody_frontier_eq hK ▸ hxfr).1
  have hpx_D : piW ξ.1 x ∈ projPlane K ξ.1 := ⟨x, hxK, rfl⟩
  change dirLine x ξ.1 ∩ interior K = ∅ ↔ piW ξ.1 x ∈ frontier (projPlane K ξ.1)
  rw [convexBody_frontier_eq hD, Set.mem_sdiff, and_iff_right hpx_D, ← piW_image_interior_eq hK ξ]
  constructor
  · intro hdisj ⟨y, hy_int, hy_eq⟩
    obtain ⟨s, hs⟩ := (piW_eq_iff_sub_smul ξ y x).mp hy_eq
    have hy_line : y ∈ dirLine x ξ.1 := ⟨s, eq_add_of_sub_eq' hs⟩
    have hmem : y ∈ dirLine x ξ.1 ∩ interior K := ⟨hy_line, hy_int⟩
    rw [hdisj] at hmem
    exact hmem
  · intro hnot
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro y ⟨⟨t, rfl⟩, hy_int⟩
    exfalso
    apply hnot
    refine ⟨x + t • ξ.1, hy_int, ?_⟩
    rw [map_add, map_smul, piW_self, smul_zero, add_zero]

theorem shadowBoundary_fiber_unique {K : Set R3} (hK : IsConvexBody K) {ξ : S2}
    (hξ : ξ ∈ segmentFreeDirs K) {z : Perp ξ.1} (hz : z ∈ frontier (projPlane K ξ.1)) :
    ∃! x : R3, x ∈ K ∧ piW ξ.1 x = z := by
  have hD := (projPlane_isConvexBody hK ξ).1
  have hzD : z ∈ projPlane K ξ.1 := (convexBody_frontier_eq hD ▸ hz).1
  rcases hzD with ⟨x₀, hx₀K, hx₀eq⟩
  have hsb_fr : ∀ y ∈ K, piW ξ.1 y = z → y ∈ frontier K := by
    intro y hyK hyeq
    rw [convexBody_frontier_eq hK]
    refine ⟨hyK, fun hy_int => hz.2 ?_⟩
    rw [← piW_image_interior_eq hK ξ]
    exact ⟨y, hy_int, hyeq⟩
  refine ⟨x₀, ⟨hx₀K, hx₀eq⟩, ?_⟩
  rintro x ⟨hxK, hxeq⟩
  by_contra hne
  have hx₀_fr : x₀ ∈ frontier K := hsb_fr x₀ hx₀K hx₀eq
  have hx_fr : x ∈ frontier K := hsb_fr x hxK hxeq
  have hseg : segment ℝ x x₀ ⊆ frontier K := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    refine hsb_fr _ (hK.convex hxK hx₀K ha hb hab) ?_
    rw [map_add, map_smul, map_smul, hxeq, hx₀eq, ← add_smul, hab, one_smul]
  exact hξ x hx_fr x₀ hx₀_fr hne hseg ((piW_eq_iff_sub_smul ξ x₀ x).mp (hx₀eq.trans hxeq.symm))

theorem obs_outside_shadow {K : Set R3} (hK : IsConvexBody K) (ξ : S2) :
    let D := projPlane K ξ.1
    IsConvexBody D ∧
    Module.finrank ℝ (Perp ξ.1) = 2 ∧
    ((0 : R3) ∈ interior K → (0 : Perp ξ.1) ∈ interior D) ∧
    piW ξ.1 '' interior K = interior D ∧
    shadowBoundary K ξ.1 = frontier K ∩ (piW ξ.1) ⁻¹' frontier D ∧
    (∀ x ∈ frontier K,
      (x ∈ frontier K \ shadowBoundary K ξ.1 ↔
        (dirLine x ξ.1 ∩ interior K).Nonempty) ∧
      (x ∈ frontier K \ shadowBoundary K ξ.1 ↔
        (IlluminatesPoint K ξ.1 x ∨ IlluminatesPoint K (-ξ.1) x))) ∧
    (ξ ∈ segmentFreeDirs K →
      ∀ z ∈ frontier D, ∃! x : R3,
        x ∈ shadowBoundary K ξ.1 ∧ K ∩ (piW ξ.1) ⁻¹' {z} = {x}) := by
  dsimp only
  have hD := projPlane_isConvexBody hK ξ
  have hint_eq := piW_image_interior_eq hK ξ
  have hsb_eq := shadowBoundary_eq_frontier_inter_preimage hK ξ
  have hξ_ne : ξ.1 ≠ 0 := by
    intro h0
    have h1 : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    rw [h0, norm_zero] at h1; norm_num at h1
  refine ⟨hD.1, hD.2,
    fun h0 => hint_eq ▸ ⟨0, h0, map_zero _⟩,
    hint_eq, hsb_eq, ?_, ?_⟩
  · intro x hxfr
    have hx_not_int : x ∉ interior K := hxfr.2
    have hline_iff : x ∈ frontier K \ shadowBoundary K ξ.1 ↔
        (dirLine x ξ.1 ∩ interior K).Nonempty := by
      simp only [Set.mem_sdiff, shadowBoundary, mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ => Set.nonempty_iff_ne_empty.mpr fun he => h ⟨hxfr, he⟩,
        fun hne => ⟨hxfr, fun ⟨_, he⟩ => hne.ne_empty he⟩⟩
    refine ⟨hline_iff, hline_iff.trans ?_⟩
    constructor
    · rintro ⟨y, ⟨t, rfl⟩, hy_int⟩
      have ht_ne : t ≠ 0 := by
        intro ht0; rw [ht0, zero_smul, add_zero] at hy_int; exact hx_not_int hy_int
      rcases lt_or_gt_of_ne ht_ne with hneg | hpos
      · right
        exact ⟨neg_ne_zero.mpr hξ_ne, -t, neg_pos.mpr hneg,
          by simpa [smul_neg, neg_smul] using hy_int⟩
      · left
        exact ⟨hξ_ne, t, hpos, hy_int⟩
    · rintro (⟨_, t, _, hy_int⟩ | ⟨_, t, _, hy_int⟩)
      · exact ⟨x + t • ξ.1, ⟨t, rfl⟩, hy_int⟩
      · exact ⟨x + (-t) • ξ.1, ⟨-t, rfl⟩, by simpa [smul_neg, neg_smul] using hy_int⟩
  · intro hξ z hz
    obtain ⟨x₀, ⟨hx₀K, hx₀z⟩, huniq⟩ := shadowBoundary_fiber_unique hK hξ hz
    have hx₀_fr : x₀ ∈ frontier K := by
      rw [convexBody_frontier_eq hK]
      refine ⟨hx₀K, fun hx₀_int => hz.2 ?_⟩
      rw [← hint_eq]
      exact ⟨x₀, hx₀_int, hx₀z⟩
    have hx₀_sb : x₀ ∈ shadowBoundary K ξ.1 := by
      rw [hsb_eq]
      exact ⟨hx₀_fr, by simpa [hx₀z] using hz⟩
    have hset : K ∩ (piW ξ.1) ⁻¹' {z} = {x₀} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hy => huniq y hy, fun hy => hy ▸ ⟨hx₀K, hx₀z⟩⟩
    refine ⟨x₀, ⟨hx₀_sb, hset⟩, ?_⟩
    rintro y ⟨_, hyset⟩
    have hy_in : y ∈ K ∩ (piW ξ.1) ⁻¹' {z} := by
      rw [hyset]
      exact Set.mem_singleton y
    rw [hset] at hy_in
    exact Set.mem_singleton_iff.mp hy_in

theorem exists_orthonormalPair_perp (ξ : S2) :
    ∃ e1 e2 : Perp ξ.1, IsOrthonormalPair e1 e2 := by
  have hfin : Module.finrank ℝ (Perp ξ.1) = 2 := finrank_perp_eq_two ξ
  let b : OrthonormalBasis (Fin 2) ℝ (Perp ξ.1) :=
    (stdOrthonormalBasis ℝ (Perp ξ.1)).reindex (finCongr hfin)
  exact ⟨b 0, b 1, b.orthonormal.1 0, b.orthonormal.1 1,
    b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)⟩

lemma norm_uVec_perp {ξ : R3} {e1 e2 : Perp ξ} (he : IsOrthonormalPair e1 e2) (θ : ℝ) :
    ‖uVec e1 e2 θ‖ = 1 := by
  rcases he with ⟨he1, he2, h12⟩
  have hsq : ‖uVec e1 e2 θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold uVec
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e1 e2, h12, he1, he2]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (uVec e1 e2 θ)]

private lemma exists_unique_angle_Ico_uVec {ξ : S2} {e1 e2 : Perp ξ.1}
    (he : IsOrthonormalPair e1 e2) :
    Set.BijOn (uVec e1 e2) (Set.Ico 0 (2 * Real.pi)) (Metric.sphere (0 : Perp ξ.1) 1) := by
  have hfin : Module.finrank ℝ (Perp ξ.1) = 2 := finrank_perp_eq_two ξ
  refine ⟨?_, ?_, ?_⟩
  · intro θ _
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_uVec_perp he θ
  · intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      have h := congrArg (fun v : Perp ξ.1 => inner ℝ e1 v) heq
      dsimp only [uVec] at h
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he.1, he.2.2] at h
      linarith
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by
      have h := congrArg (fun v : Perp ξ.1 => inner ℝ e2 v) heq
      dsimp only [uVec] at h
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he.2.1, real_inner_comm e1 e2, he.2.2] at h
      linarith
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    have hreal : θ₁ = (k : ℝ) * (2 * Real.pi) + θ₂ := by
      have hre := congrArg (fun z : ℂ => (z * (-Complex.I)).re) hk
      simpa [add_mul, mul_assoc] using hre
    have hk0 : k = 0 := by
      have hpi : 0 < 2 * Real.pi := by positivity
      have hlt1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hθ₁.2, hθ₂.1]
      have hgt1 : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hθ₁.1, hθ₂.2]
      have hk_lt : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hlt1 hpi.le
      have hk_gt : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right hgt1 hpi.le
      have hk_lt' : k < 1 := by exact_mod_cast hk_lt
      have hk_gt' : -1 < k := by exact_mod_cast hk_gt
      omega
    subst hk0
    simpa using hreal
  · intro u hu
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    let v : Fin 2 → Perp ξ.1 := ![e1, e2]
    have horth : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j
      · change inner ℝ e1 e1 = 1; rw [real_inner_self_eq_norm_sq, he.1, one_pow]
      · exact he.2.2
      · change inner ℝ e2 e1 = 0; rw [real_inner_comm e1 e2, he.2.2]
      · change inner ℝ e2 e2 = 1; rw [real_inner_self_eq_norm_sq, he.2.1, one_pow]
    let bas : Module.Basis (Fin 2) ℝ (Perp ξ.1) :=
      basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hfin])
    have hu_basis : u = (bas.repr u 0) • e1 + (bas.repr u 1) • e2 := by
      have hsum := (bas.sum_repr u).symm
      rw [Fin.sum_univ_two] at hsum
      simpa [bas, v] using hsum
    have hcoef0 : bas.repr u 0 = inner ℝ e1 u := by
      conv_rhs => rw [hu_basis]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he.1, he.2.2]; ring
    have hcoef1 : bas.repr u 1 = inner ℝ e2 u := by
      conv_rhs => rw [hu_basis]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he.2.1, real_inner_comm e1 e2, he.2.2]; ring
    have hu_repr : u = (inner ℝ e1 u) • e1 + (inner ℝ e2 u) • e2 := by
      rw [← hcoef0, ← hcoef1]; exact hu_basis
    let a : ℝ := inner ℝ e1 u
    let b' : ℝ := inner ℝ e2 u
    have hab : a ^ 2 + b' ^ 2 = 1 := by
      have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
      rw [← real_inner_self_eq_norm_sq, hu_repr] at hnorm
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm e1 e2, he.2.2, he.1, he.2.1] at hnorm
      nlinarith
    let c : ℂ := ⟨a, b'⟩
    have hc_norm : ‖c‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [c]; nlinarith [Real.sqrt_one]
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
    have hcos : Real.cos c.arg = a := by rw [Complex.cos_arg hc_ne, hc_norm, div_one]
    have hsin : Real.sin c.arg = b' := by rw [Complex.sin_arg, hc_norm, div_one]
    by_cases harg : 0 ≤ c.arg
    · refine ⟨c.arg, ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi c) (by linarith [Real.pi_pos])⟩, ?_⟩
      unfold uVec; rw [hcos, hsin, ← hu_repr]
    · push Not at harg
      refine ⟨c.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg c, Real.pi_pos],
        by linarith⟩, ?_⟩
      unfold uVec; rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin, ← hu_repr]

def polarShadowProj (K : Set R3) (ξ : R3) (e1 e2 : Perp ξ) (θ : ℝ) : Perp ξ :=
  (gauge (projPlane K ξ) (uVec e1 e2 θ))⁻¹ • uVec e1 e2 θ

def polarShadowCurve (K : Set R3) (ξ : R3) (e1 e2 : Perp ξ) (θ : ℝ) : R3 :=
  Classical.epsilon (fun x : R3 => x ∈ K ∧ piW ξ x = polarShadowProj K ξ e1 e2 θ)

def polarBasis1 (ξ : S2) : Perp ξ.1 := (exists_orthonormalPair_perp ξ).choose

def polarBasis2 (ξ : S2) : Perp ξ.1 := (exists_orthonormalPair_perp ξ).choose_spec.choose

lemma polarBasis_orthonormal (ξ : S2) : IsOrthonormalPair (polarBasis1 ξ) (polarBasis2 ξ) :=
  (exists_orthonormalPair_perp ξ).choose_spec.choose_spec

def canonicalShadowCurve (K : Set R3) (ξ : S2) : ℝ → R3 :=
  polarShadowCurve K ξ.1 (polarBasis1 ξ) (polarBasis2 ξ)

def IsSimpleClosedParam (S : Set R3) (η : ℝ → R3) (α β : ℝ) : Prop :=
  α < β ∧ ContinuousOn η (Set.Icc α β) ∧ η α = η β ∧ Set.BijOn η (Set.Ico α β) S

theorem cLength_congr_eqOn (C : Set R3) {η₁ η₂ : ℝ → R3} {α β : ℝ}
    (heq : Set.EqOn η₁ η₂ (Set.Icc α β)) :
    cLength C η₁ α β = cLength C η₂ α β := by
  unfold cLength
  refine iSup_congr fun P => Finset.sum_congr rfl fun r _ => ?_
  have hmem : ∀ i : Fin (P.N + 1), P.t i ∈ Set.Icc α β := fun i =>
    ⟨P.head_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le i)),
     (P.strictMono.monotone (Fin.le_last i)).trans P.last_eq.le⟩
  rw [heq (hmem r.succ), heq (hmem r.castSucc)]

theorem cLength_shift_add (C : Set R3) (η : ℝ → R3) (α β c : ℝ) :
    cLength C (fun t => η (t + c)) α β = cLength C η (α + c) (β + c) := by
  let shiftFwd : StrictPartition α β → StrictPartition (α + c) (β + c) := fun P =>
    { N := P.N
      hN := P.hN
      t := fun i => P.t i + c
      strictMono := fun i j hij => by dsimp only; linarith [P.strictMono hij]
      head_eq := by simp [P.head_eq]
      last_eq := by simp [P.last_eq] }
  let shiftBwd : StrictPartition (α + c) (β + c) → StrictPartition α β := fun Q =>
    { N := Q.N
      hN := Q.hN
      t := fun i => Q.t i - c
      strictMono := fun i j hij => by dsimp only; linarith [Q.strictMono hij]
      head_eq := by linarith [Q.head_eq]
      last_eq := by linarith [Q.last_eq] }
  apply le_antisymm
  · refine iSup_le fun P => ?_
    exact le_iSup_of_le (shiftFwd P) le_rfl
  · refine iSup_le fun Q => ?_
    refine le_iSup_of_le (shiftBwd Q) ?_
    have heq : ∑ r : Fin Q.N,
        ENNReal.ofReal (minkowskiNorm C (η (Q.t r.succ) - η (Q.t r.castSucc))) =
      ∑ r : Fin (shiftBwd Q).N,
        ENNReal.ofReal (minkowskiNorm C (η ((shiftBwd Q).t r.succ + c) -
          η ((shiftBwd Q).t r.castSucc + c))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [shiftBwd]
      simp only [sub_add_cancel]
    exact heq.le

private lemma cyclic_shift_simpleClosedParam {C S : Set R3}
    (hC : IsConvexBody C) (h0C : (0 : R3) ∈ interior C)
    {η : ℝ → R3} {α β : ℝ} (hη : IsSimpleClosedParam S η α β)
    {s : ℝ} (hs : s ∈ Set.Ico α β) :
    let T : ℝ := β - α
    let d : ℝ := β - s
    let η_rot : ℝ → R3 := fun u => if u ≤ d then η (u + s) else η (u + (α - d))
    IsSimpleClosedParam S η_rot 0 T ∧
    η_rot 0 = η s ∧
    cLength C η_rot 0 T = cLength C η α β := by
  rcases hη with ⟨hαβ, hcont, hper, hbij⟩
  intro T d η_rot
  have hT_pos : 0 < T := sub_pos.mpr hαβ
  have hd_pos : 0 < d := sub_pos.mpr hs.2
  have hd_le_T : d ≤ T := by dsimp only [d, T]; linarith [hs.1]
  have heq_left : Set.EqOn η_rot (fun u => η (u + s)) (Set.Icc 0 d) := fun u hu =>
    ite_eq_left hu.2
  have heq_right : Set.EqOn η_rot (fun u => η (u + (α - d))) (Set.Icc d T) := by
    intro u hu
    dsimp only [η_rot]
    split_ifs with hud
    · have hu_eq : u = d := le_antisymm hud hu.1
      subst hu_eq
      have h1 : d + s = β := by dsimp only [d]; ring
      have h2 : d + (α - d) = α := by ring
      rw [h1, h2, hper]
    · rfl
  have hcont_left : ContinuousOn (fun u => η (u + s)) (Set.Icc 0 d) :=
    hcont.comp (continuousOn_id.add continuousOn_const) fun u hu => by
      rw [Set.mem_Icc] at hu ⊢
      exact ⟨by linarith [hs.1], by dsimp only [d] at hu; linarith⟩
  have hcont_right : ContinuousOn (fun u => η (u + (α - d))) (Set.Icc d T) :=
    hcont.comp (continuousOn_id.add continuousOn_const) fun u hu => by
      rw [Set.mem_Icc] at hu ⊢
      exact ⟨by linarith, by dsimp only [d, T] at hu ⊢; linarith [hs.2]⟩
  have hcont_rot : ContinuousOn η_rot (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro u₀ hu₀ ε hε
    by_cases hu₀_lt : u₀ < d
    · obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousOn_iff.mp hcont_left u₀ ⟨hu₀.1, hu₀_lt.le⟩ ε hε
      refine ⟨min δ₁ (d - u₀), lt_min hδ₁ (sub_pos.mpr hu₀_lt), fun u hu hdist => ?_⟩
      have hud : u ≤ d := by
        rw [Real.dist_eq] at hdist
        have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2
        linarith
      rw [heq_left ⟨hu.1, hud⟩, heq_left ⟨hu₀.1, hu₀_lt.le⟩]
      exact hb₁ u ⟨hu.1, hud⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
    · push Not at hu₀_lt
      by_cases hu₀_gt : d < u₀
      · obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousOn_iff.mp hcont_right u₀ ⟨hu₀_gt.le, hu₀.2⟩ ε hε
        refine ⟨min δ₂ (u₀ - d), lt_min hδ₂ (sub_pos.mpr hu₀_gt), fun u hu hdist => ?_⟩
        have hdu : d ≤ u := by
          rw [Real.dist_eq] at hdist
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).1
          linarith
        rw [heq_right ⟨hdu, hu.2⟩, heq_right ⟨hu₀_gt.le, hu₀.2⟩]
        exact hb₂ u ⟨hdu, hu.2⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
      · have hu₀_eq : u₀ = d := le_antisymm (not_lt.mp hu₀_gt) hu₀_lt
        subst hu₀_eq
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousOn_iff.mp hcont_left d ⟨hd_pos.le, le_rfl⟩ ε hε
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousOn_iff.mp hcont_right d ⟨le_rfl, hd_le_T⟩ ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdist => ?_⟩
        rcases le_total u d with hud | hdu
        · rw [heq_left ⟨hu.1, hud⟩, heq_left ⟨hd_pos.le, le_rfl⟩]
          exact hb₁ u ⟨hu.1, hud⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
        · rw [heq_right ⟨hdu, hu.2⟩, heq_right ⟨le_rfl, hd_le_T⟩]
          exact hb₂ u ⟨hdu, hu.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
  have h0_val : η_rot 0 = η s := by
    dsimp only [η_rot]
    rw [ite_eq_left hd_pos.le, zero_add]
  have hT_val : η_rot T = η s := by
    rw [heq_right ⟨hd_le_T, le_rfl⟩]
    dsimp only
    have : T + (α - d) = s := by dsimp only [T, d]; ring
    rw [this]
  have hbij_rot : Set.BijOn η_rot (Set.Ico 0 T) S := by
    let rotIdx : ℝ → ℝ := fun u => if u < d then u + s else u + (α - d)
    have hrot_eq : ∀ u ∈ Set.Ico 0 T, η_rot u = η (rotIdx u) := by
      intro u hu
      dsimp only [η_rot, rotIdx]
      by_cases hlt : u < d
      · rw [ite_eq_left hlt.le, ite_eq_left hlt]
      · by_cases heq : u = d
        · subst heq
          rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl d)]
          have h1 : d + s = β := by dsimp only [d]; ring
          have h2 : d + (α - d) = α := by ring
          rw [h1, h2, hper]
        · have hgt : d < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [ite_eq_right (not_le.mpr hgt), ite_eq_right hlt]
    have hrot_bij : Set.BijOn rotIdx (Set.Ico 0 T) (Set.Ico α β) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        dsimp only [rotIdx]
        split_ifs with hlt
        · exact ⟨by linarith [hs.1, hu.1], by dsimp only [d] at hlt; linarith⟩
        · exact ⟨by linarith, by dsimp only [T, d] at hu ⊢; linarith [hu.2, hs.2]⟩
      · intro u₁ hu₁ u₂ hu₂ heq_r
        dsimp only [rotIdx] at heq_r
        split_ifs at heq_r with h1 h2 h2
        · linarith
        · exfalso; dsimp only [T, d] at hu₂; linarith [hu₁.1, hu₂.2]
        · exfalso; dsimp only [T, d] at hu₁; linarith [hu₂.1, hu₁.2]
        · linarith
      · intro t ht
        by_cases hst : s ≤ t
        · refine ⟨t - s, ⟨by linarith, by dsimp only [T]; linarith [ht.2, hs.1]⟩, ?_⟩
          dsimp only [rotIdx]
          rw [ite_eq_left (by dsimp only [d]; linarith [ht.2])]
          ring
        · push Not at hst
          refine ⟨d + (t - α), ⟨by linarith [ht.1], by dsimp only [T, d]; linarith⟩, ?_⟩
          dsimp only [rotIdx]
          rw [ite_eq_right (by linarith [ht.1])]
          ring
    exact (hbij.comp hrot_bij).congr fun u hu => (hrot_eq u hu).symm
  have hlen_eq : cLength C η_rot 0 T = cLength C η α β := by
    rw [cLength_add hC h0C η_rot hd_pos.le hd_le_T,
      cLength_congr_eqOn C heq_left, cLength_shift_add C η 0 d s,
      cLength_congr_eqOn C heq_right, cLength_shift_add C η d T (α - d)]
    have h1 : 0 + s = s := zero_add s
    have h2 : d + s = β := by dsimp only [d]; ring
    have h3 : d + (α - d) = α := by ring
    have h4 : T + (α - d) = s := by dsimp only [T, d]; ring
    rw [h1, h2, h3, h4, add_comm, ← cLength_add hC h0C η hs.1 hs.2.le]
  exact ⟨⟨hT_pos, hcont_rot, h0_val.trans hT_val.symm, hbij_rot⟩, h0_val, hlen_eq⟩

private lemma continuousOn_injOn_Ioo_strictMono_or_strictAnti {α β : ℝ} (hαβ : α < β)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioo α β)) (hinj : Set.InjOn φ (Set.Ioo α β)) :
    StrictMonoOn φ (Set.Ioo α β) ∨ StrictAntiOn φ (Set.Ioo α β) := by
  have htriple : ∀ {a b c : ℝ}, a ∈ Set.Ioo α β → b ∈ Set.Ioo α β → c ∈ Set.Ioo α β →
      a < b → b < c → (φ a < φ b ∧ φ b < φ c) ∨ (φ c < φ b ∧ φ b < φ a) := by
    intro a b c ha hb hc hab hbc
    have hne_ab : φ a ≠ φ b := fun h => hab.ne (hinj ha hb h)
    have hne_bc : φ b ≠ φ c := fun h => hbc.ne (hinj hb hc h)
    have hne_ac : φ a ≠ φ c := fun h => (hab.trans hbc).ne (hinj ha hc h)
    have hcont_ab : ContinuousOn φ (Set.Icc a b) :=
      hcont.mono fun x hx => ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    have hcont_bc : ContinuousOn φ (Set.Icc b c) :=
      hcont.mono fun x hx => ⟨lt_of_lt_of_le hb.1 hx.1, lt_of_le_of_lt hx.2 hc.2⟩
    rcases lt_or_gt_of_ne hne_ab with hab' | hab' <;>
      rcases lt_or_gt_of_ne hne_bc with hbc' | hbc'
    · exact Or.inl ⟨hab', hbc'⟩
    · exfalso
      rcases lt_or_gt_of_ne hne_ac with hac' | hac'
      · obtain ⟨z, hz_mem, hφz⟩ := intermediate_value_Icc hab.le hcont_ab ⟨hac'.le, hbc'.le⟩
        have hz_Ioo : z ∈ Set.Ioo α β :=
          ⟨lt_of_lt_of_le ha.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hb.2⟩
        exact (lt_of_le_of_lt hz_mem.2 hbc).ne (hinj hz_Ioo hc hφz)
      · obtain ⟨z, hz_mem, hφz⟩ := intermediate_value_Icc' hbc.le hcont_bc ⟨hac'.le, hab'.le⟩
        have hz_Ioo : z ∈ Set.Ioo α β :=
          ⟨lt_of_lt_of_le hb.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hc.2⟩
        exact (lt_of_lt_of_le hab hz_mem.1).ne (hinj ha hz_Ioo hφz.symm)
    · exfalso
      rcases lt_or_gt_of_ne hne_ac with hac' | hac'
      · obtain ⟨z, hz_mem, hφz⟩ := intermediate_value_Icc hbc.le hcont_bc ⟨hab'.le, hac'.le⟩
        have hz_Ioo : z ∈ Set.Ioo α β :=
          ⟨lt_of_lt_of_le hb.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hc.2⟩
        exact (lt_of_lt_of_le hab hz_mem.1).ne (hinj ha hz_Ioo hφz.symm)
      · obtain ⟨z, hz_mem, hφz⟩ := intermediate_value_Icc' hab.le hcont_ab ⟨hbc'.le, hac'.le⟩
        have hz_Ioo : z ∈ Set.Ioo α β :=
          ⟨lt_of_lt_of_le ha.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hb.2⟩
        exact (lt_of_le_of_lt hz_mem.2 hbc).ne (hinj hz_Ioo hc hφz)
    · exact Or.inr ⟨hbc', hab'⟩
  have hiff_triple : ∀ {a b c : ℝ}, a ∈ Set.Ioo α β → b ∈ Set.Ioo α β → c ∈ Set.Ioo α β →
      a < b → b < c → (φ a < φ b ↔ φ b < φ c) ∧ (φ a < φ b ↔ φ a < φ c) := by
    intro a b c ha hb hc hab hbc
    rcases htriple ha hb hc hab hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun _ => h1.trans h2, fun _ => h1⟩⟩
    · exact ⟨⟨fun h => absurd h (not_lt.mpr h2.le), fun h => absurd h (not_lt.mpr h1.le)⟩,
        ⟨fun h => absurd h (not_lt.mpr h2.le), fun h => absurd h (not_lt.mpr (h1.trans h2).le)⟩⟩
  let m₁ : ℝ := (2 * α + β) / 3
  let m₂ : ℝ := (α + 2 * β) / 3
  have hm₁ : m₁ ∈ Set.Ioo α β := ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩
  have hm₂ : m₂ ∈ Set.Ioo α β := ⟨by dsimp [m₂]; linarith, by dsimp [m₂]; linarith⟩
  have hm12 : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hsame : ∀ {x y : ℝ}, x ∈ Set.Ioo α β → y ∈ Set.Ioo α β → x < y →
      (φ x < φ y ↔ φ m₁ < φ m₂) := by
    intro x y hx hy hxy
    let p : ℝ := (α + min x m₁) / 2
    have hp_lt_x : p < x := by dsimp [p]; linarith [hx.1, min_le_left x m₁]
    have hp_lt_m1 : p < m₁ := by dsimp [p]; linarith [hm₁.1, min_le_right x m₁]
    have hp : p ∈ Set.Ioo α β := ⟨by dsimp [p]; linarith [lt_min hx.1 hm₁.1], hp_lt_x.trans hx.2⟩
    have h1 := (hiff_triple hp hx hy hp_lt_x hxy).1
    have h2 := (hiff_triple hp hm₁ hm₂ hp_lt_m1 hm12).1
    have h3 : φ p < φ x ↔ φ p < φ m₁ := by
      rcases lt_trichotomy x m₁ with hlt | rfl | hgt
      · exact (hiff_triple hp hx hm₁ hp_lt_x hlt).2
      · exact Iff.rfl
      · exact (hiff_triple hp hm₁ hx hp_lt_m1 hgt).2.symm
    exact h1.symm.trans (h3.trans h2)
  have hne_m : φ m₁ ≠ φ m₂ := fun h => hm12.ne (hinj hm₁ hm₂ h)
  rcases lt_or_gt_of_ne hne_m with hpos | hneg
  · left
    intro x hx y hy hxy
    exact (hsame hx hy hxy).mpr hpos
  · right
    intro x hx y hy hxy
    have hnot : ¬ φ x < φ y := fun h => not_lt_of_gt hneg ((hsame hx hy hxy).mp h)
    exact lt_of_le_of_ne (not_lt.mp hnot) fun heq => hxy.ne (hinj hx hy heq.symm)

private lemma cLength_le_of_matching_basepoint {C S : Set R3}
    (hC_symm : ∀ x : R3, x ∈ C ↔ -x ∈ C)
    {η₁ η₂ : ℝ → R3} {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : IsSimpleClosedParam S η₁ α₁ β₁)
    (h₂ : IsSimpleClosedParam S η₂ α₂ β₂)
    (hbase : η₁ α₁ = η₂ α₂) :
    cLength C η₁ α₁ β₁ ≤ cLength C η₂ α₂ β₂ := by
  rcases h₁ with ⟨hαβ₁, hcont₁, hper₁, hbij₁⟩
  rcases h₂ with ⟨hαβ₂, hcont₂, hper₂, hbij₂⟩
  have hex_φ : ∀ t ∈ Set.Ioo α₁ β₁, ∃ u ∈ Set.Ioo α₂ β₂, η₂ u = η₁ t := by
    intro t ht
    have ht_Ico : t ∈ Set.Ico α₁ β₁ := ⟨ht.1.le, ht.2⟩
    obtain ⟨u, hu_Ico, hu_eq⟩ := hbij₂.surjOn (hbij₁.mapsTo ht_Ico)
    have hu_ne : u ≠ α₂ := by
      intro huα
      subst huα
      have : η₁ t = η₁ α₁ := hu_eq.symm.trans hbase.symm
      exact ht.1.ne' (hbij₁.injOn ht_Ico ⟨le_rfl, hαβ₁⟩ this)
    exact ⟨u, ⟨lt_of_le_of_ne hu_Ico.1 hu_ne.symm, hu_Ico.2⟩, hu_eq⟩
  let φ : ℝ → ℝ := fun t =>
    if ht : t ∈ Set.Ioo α₁ β₁ then (hex_φ t ht).choose else α₂
  have hφ_mem : ∀ {t : ℝ}, t ∈ Set.Ioo α₁ β₁ → φ t ∈ Set.Ioo α₂ β₂ := by
    intro t ht; dsimp only [φ]; rw [dite_eq_left ht]; exact (hex_φ t ht).choose_spec.1
  have hφ_eq : ∀ {t : ℝ}, t ∈ Set.Ioo α₁ β₁ → η₂ (φ t) = η₁ t := by
    intro t ht; dsimp only [φ]; rw [dite_eq_left ht]; exact (hex_φ t ht).choose_spec.2
  have hφ_inj : Set.InjOn φ (Set.Ioo α₁ β₁) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hη_eq : η₁ t₁ = η₁ t₂ := (hφ_eq ht₁).symm.trans ((congrArg η₂ heq).trans (hφ_eq ht₂))
    exact hbij₁.injOn ⟨ht₁.1.le, ht₁.2⟩ ⟨ht₂.1.le, ht₂.2⟩ hη_eq
  have hφ_cont : ContinuousOn φ (Set.Ioo α₁ β₁) := by
    intro t₀ ht₀
    rw [continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds ht₀)]
    rw [ContinuousAt, tendsto_iff_seq_tendsto]
    intro tseq htseq_tend
    by_contra hnot_tend
    rw [Metric.tendsto_atTop] at hnot_tend
    push Not at hnot_tend
    rcases hnot_tend with ⟨ε, hε, hbad⟩
    have hev_in : ∀ᶠ n in atTop, tseq n ∈ Set.Ioo α₁ β₁ :=
      htseq_tend.eventually (isOpen_Ioo.mem_nhds ht₀)
    rcases Filter.eventually_atTop.mp hev_in with ⟨N₀, hN₀⟩
    have hpick : ∀ k : ℕ, ∃ n : ℕ, N₀ + k ≤ n ∧ ε ≤ dist (φ (tseq n)) (φ t₀) :=
      fun k => hbad (N₀ + k)
    choose nseq hn_ge hn_dist using hpick
    have hu_in_Icc : ∀ k : ℕ, φ (tseq (nseq k)) ∈ Set.Icc α₂ β₂ := fun k => by
      have hn_k := hn_ge k
      have ht_in := hN₀ (nseq k) (by omega)
      exact ⟨(hφ_mem ht_in).1.le, (hφ_mem ht_in).2.le⟩
    obtain ⟨u_star, hu_star_Icc, ψ, hψ_mono, hu_tend⟩ :=
      isCompact_Icc.tendsto_subseq hu_in_Icc
    have ht_sub_tend : Tendsto (fun k => tseq (nseq (ψ k))) atTop (𝓝 t₀) :=
      htseq_tend.comp (tendsto_atTop_mono (fun k => by
        have h1 : k ≤ ψ k := hψ_mono.id_le k
        have h2 := hn_ge (ψ k)
        change k ≤ nseq (ψ k)
        omega) tendsto_id)
    have hη2_tend : Tendsto (fun k => η₂ (φ (tseq (nseq (ψ k))))) atTop (𝓝 (η₂ u_star)) :=
      (hcont₂.continuousWithinAt hu_star_Icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Eventually.of_forall fun k => hu_in_Icc (ψ k)))
    have hη1_tend : Tendsto (fun k => η₁ (tseq (nseq (ψ k)))) atTop (𝓝 (η₁ t₀)) :=
      (hcont₁.continuousWithinAt ⟨ht₀.1.le, ht₀.2.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_sub_tend
          (Eventually.of_forall fun k => by
            have h2 := hn_ge (ψ k)
            have h := hN₀ (nseq (ψ k)) (by omega)
            exact ⟨h.1.le, h.2.le⟩))
    have hval_eq : ∀ k : ℕ, η₂ (φ (tseq (nseq (ψ k)))) = η₁ (tseq (nseq (ψ k))) := fun k => by
      have h2 := hn_ge (ψ k)
      exact hφ_eq (hN₀ (nseq (ψ k)) (by omega))
    have hη_star : η₂ u_star = η₁ t₀ :=
      tendsto_nhds_unique hη2_tend (by simpa [hval_eq] using hη1_tend)
    have hu_star_ne_β : u_star ≠ β₂ := by
      intro hub
      subst hub
      have : η₁ t₀ = η₁ α₁ := hη_star.symm.trans (hper₂.symm.trans hbase.symm)
      exact ht₀.1.ne' (hbij₁.injOn ⟨ht₀.1.le, ht₀.2⟩ ⟨le_rfl, hαβ₁⟩ this)
    have hu_star_Ico : u_star ∈ Set.Ico α₂ β₂ :=
      ⟨hu_star_Icc.1, lt_of_le_of_ne hu_star_Icc.2 hu_star_ne_β⟩
    have hu_eq_φt0 : u_star = φ t₀ :=
      hbij₂.injOn hu_star_Ico ⟨(hφ_mem ht₀).1.le, (hφ_mem ht₀).2⟩
        (hη_star.trans (hφ_eq ht₀).symm)
    have hdist_ge : ε ≤ dist u_star (φ t₀) :=
      ge_of_tendsto (hu_tend.dist tendsto_const_nhds)
        (Eventually.of_forall fun k => hn_dist (ψ k))
    rw [hu_eq_φt0, dist_self] at hdist_ge
    linarith
  rcases continuousOn_injOn_Ioo_strictMono_or_strictAnti hαβ₁ hφ_cont hφ_inj with hmono | hanti
  · refine iSup_le fun P => ?_
    let q : Fin (P.N + 1) → ℝ := fun i =>
      if hi0 : i = 0 then α₂
      else if hil : i = Fin.last P.N then β₂
      else φ (P.t i)
    have hP_int : ∀ {i : Fin (P.N + 1)}, i ≠ 0 → i ≠ Fin.last P.N → P.t i ∈ Set.Ioo α₁ β₁ := by
      intro i hi0 hil
      have h0i : 0 < i := Fin.pos_iff_ne_zero.mpr hi0
      have hil' : i < Fin.last P.N := lt_of_le_of_ne (Fin.le_last i) hil
      exact ⟨by linarith [P.head_eq, P.strictMono h0i],
        by linarith [P.last_eq, P.strictMono hil']⟩
    have hq_strict : StrictMono q := by
      intro i j hij
      have hj0 : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
      have hil : i ≠ Fin.last P.N := (lt_of_lt_of_le hij (Fin.le_last j)).ne
      dsimp only [q]
      rw [dite_eq_right hil, dite_eq_right hj0]
      by_cases hi0 : i = 0
      · rw [dite_eq_left hi0]
        by_cases hjl : j = Fin.last P.N
        · rw [dite_eq_left hjl]; exact hαβ₂
        · rw [dite_eq_right hjl]; exact (hφ_mem (hP_int hj0 hjl)).1
      · rw [dite_eq_right hi0]
        by_cases hjl : j = Fin.last P.N
        · rw [dite_eq_left hjl]; exact (hφ_mem (hP_int hi0 hil)).2
        · rw [dite_eq_right hjl]; exact hmono (hP_int hi0 hil) (hP_int hj0 hjl) (P.strictMono hij)
    have hq0 : q 0 = α₂ := by simp [q]
    have hqlast : q (Fin.last P.N) = β₂ := by
      dsimp only [q]
      have hne : (Fin.last P.N : Fin (P.N + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; have := P.hN; omega
      simp [hne]
    let Q : StrictPartition α₂ β₂ := ⟨P.N, P.hN, q, hq_strict, hq0, hqlast⟩
    have hval : ∀ i : Fin (P.N + 1), η₂ (q i) = η₁ (P.t i) := by
      intro i
      dsimp only [q]
      split_ifs with hi0 hil
      · subst hi0; rw [P.head_eq, hbase]
      · subst hil; rw [P.last_eq, ← hper₂, ← hbase, hper₁]
      · exact hφ_eq (hP_int hi0 hil)
    have hsum_eq : ∑ r : Fin P.N, ENNReal.ofReal (minkowskiNorm C
      (η₁ (P.t r.succ) - η₁ (P.t r.castSucc))) =
        ∑ r : Fin Q.N, ENNReal.ofReal (minkowskiNorm C
          (η₂ (Q.t r.succ) - η₂ (Q.t r.castSucc))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [Q]
      rw [hval r.succ, hval r.castSucc]
    rw [hsum_eq]
    exact le_iSup (fun R : StrictPartition α₂ β₂ =>
      ∑ r : Fin R.N, ENNReal.ofReal (minkowskiNorm C (η₂ (R.t r.succ) - η₂ (R.t r.castSucc)))) Q
  · refine iSup_le fun P => ?_
    let revIdx : Fin (P.N + 1) → Fin (P.N + 1) := fun i => ⟨P.N - i.val, by omega⟩
    let q : Fin (P.N + 1) → ℝ := fun i =>
      if hi0 : i = 0 then α₂
      else if hil : i = Fin.last P.N then β₂
      else φ (P.t (revIdx i))
    have hrev_int : ∀ {i : Fin (P.N + 1)}, i ≠ 0 → i ≠ Fin.last P.N →
        P.t (revIdx i) ∈ Set.Ioo α₁ β₁ := by
      intro i hi0 hil
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
      have hi_lt : i.val < P.N := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun h => hil (Fin.ext h)
      have h0r : (0 : Fin (P.N + 1)) < revIdx i := by change 0 < P.N - i.val; omega
      have hrl : revIdx i < Fin.last P.N := by change P.N - i.val < P.N; omega
      exact ⟨by linarith [P.head_eq, P.strictMono h0r],
        by linarith [P.last_eq, P.strictMono hrl]⟩
    have hq_strict : StrictMono q := by
      intro i j hij
      have hj0 : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
      have hil : i ≠ Fin.last P.N := (lt_of_lt_of_le hij (Fin.le_last j)).ne
      dsimp only [q]
      rw [dite_eq_right hil, dite_eq_right hj0]
      by_cases hi0 : i = 0
      · rw [dite_eq_left hi0]
        by_cases hjl : j = Fin.last P.N
        · rw [dite_eq_left hjl]; exact hαβ₂
        · rw [dite_eq_right hjl]; exact (hφ_mem (hrev_int hj0 hjl)).1
      · rw [dite_eq_right hi0]
        by_cases hjl : j = Fin.last P.N
        · rw [dite_eq_left hjl]; exact (hφ_mem (hrev_int hi0 hil)).2
        · rw [dite_eq_right hjl]
          have hrev_gt : revIdx j < revIdx i := by
            have hij_v : i.val < j.val := hij
            have hj_le : j.val ≤ P.N := Nat.le_of_lt_succ j.isLt
            change P.N - j.val < P.N - i.val
            omega
          exact hanti (hrev_int hj0 hjl) (hrev_int hi0 hil) (P.strictMono hrev_gt)
    have hq0 : q 0 = α₂ := by simp [q]
    have hqlast : q (Fin.last P.N) = β₂ := by
      dsimp only [q]
      have hne : (Fin.last P.N : Fin (P.N + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; have := P.hN; omega
      simp [hne]
    let Q : StrictPartition α₂ β₂ := ⟨P.N, P.hN, q, hq_strict, hq0, hqlast⟩
    have hval : ∀ i : Fin (P.N + 1), η₂ (q i) = η₁ (P.t (revIdx i)) := by
      intro i
      dsimp only [q]
      split_ifs with hi0 hil
      · subst hi0
        have hr0 : revIdx 0 = Fin.last P.N := by ext; simp [revIdx]
        rw [hr0, P.last_eq, ← hper₁, hbase]
      · subst hil
        have hrl : revIdx (Fin.last P.N) = 0 := by ext; simp [revIdx]
        rw [hrl, P.head_eq, ← hper₂, ← hbase]
      · exact hφ_eq (hrev_int hi0 hil)
    let eRev : Fin P.N ≃ Fin P.N :=
      { toFun := fun r => ⟨P.N - 1 - r.val, by omega⟩
        invFun := fun r => ⟨P.N - 1 - r.val, by omega⟩
        left_inv := fun r => by ext; dsimp only; omega
        right_inv := fun r => by ext; dsimp only; omega }
    have hsum_eq : ∑ r : Fin P.N, ENNReal.ofReal (minkowskiNorm C
      (η₁ (P.t r.succ) - η₁ (P.t r.castSucc))) =
        ∑ r : Fin Q.N, ENNReal.ofReal (minkowskiNorm C
          (η₂ (Q.t r.succ) - η₂ (Q.t r.castSucc))) := by
      dsimp only [Q]
      rw [← Equiv.sum_comp eRev]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hval r.succ, hval r.castSucc]
      have hs1 : revIdx r.succ = (eRev r).castSucc := by
        ext; simp only [revIdx, eRev, Equiv.coe_fn_mk, Fin.val_succ, Fin.val_castSucc]; omega
      have hs2 : revIdx r.castSucc = (eRev r).succ := by
        ext; simp only [revIdx, eRev, Equiv.coe_fn_mk, Fin.val_succ, Fin.val_castSucc]; omega
      rw [hs1, hs2]
      unfold minkowskiNorm
      rw [gauge_sub_symm hC_symm]
    rw [hsum_eq]
    exact le_iSup (fun R : StrictPartition α₂ β₂ =>
      ∑ r : Fin R.N, ENNReal.ofReal (minkowskiNorm C (η₂ (R.t r.succ) - η₂ (R.t r.castSucc)))) Q

theorem cLength_eq_of_isSimpleClosedParam {C S : Set R3}
    (hC : IsConvexBody C) (hC_symm : ∀ x : R3, x ∈ C ↔ -x ∈ C)
    (h0C : (0 : R3) ∈ interior C)
    {η₁ η₂ : ℝ → R3} {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : IsSimpleClosedParam S η₁ α₁ β₁)
    (h₂ : IsSimpleClosedParam S η₂ α₂ β₂) :
    cLength C η₁ α₁ β₁ = cLength C η₂ α₂ β₂ := by
  have hα₁_S : η₁ α₁ ∈ S := h₁.2.2.2.mapsTo ⟨le_rfl, h₁.1⟩
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := h₂.2.2.2.surjOn hα₁_S
  obtain ⟨h₂_rot, hbase_rot, hlen_rot⟩ := cyclic_shift_simpleClosedParam hC h0C h₂ hs₂
  have hbase_match : η₁ α₁ = _ := hs₂_eq.symm.trans hbase_rot.symm
  rw [← hlen_rot]
  exact le_antisymm
    (cLength_le_of_matching_basepoint hC_symm h₁ h₂_rot hbase_match)
    (cLength_le_of_matching_basepoint hC_symm h₂_rot h₁ hbase_match.symm)

def shadowBoundaryLength (C K : Set R3) (ξ : S2) : ℝ≥0∞ :=
  cLength C (canonicalShadowCurve K ξ) 0 (2 * Real.pi)

theorem obs_shadow_curve_and_length {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {ξ : S2} (hξ : ξ ∈ segmentFreeDirs K) :
    let D := projPlane K ξ.1
    IsCompact (shadowBoundary K ξ.1) ∧
    (∃ (homeoProj : shadowBoundary K ξ.1 ≃ₜ frontier D),
      ∀ x : shadowBoundary K ξ.1, (homeoProj x).1 = piW ξ.1 x.1) ∧
    Nonempty (shadowBoundary K ξ.1 ≃ₜ Metric.sphere (0 : Perp ξ.1) 1) ∧
    (∀ (e1 e2 : Perp ξ.1), IsOrthonormalPair e1 e2 →
      Continuous (polarShadowCurve K ξ.1 e1 e2) ∧
      IsSimpleClosedParam (shadowBoundary K ξ.1) (polarShadowCurve K ξ.1 e1 e2) 0 (2 * Real.pi) ∧
      (∀ θ : ℝ, ∃! x : R3, x ∈ shadowBoundary K ξ.1 ∧
        ∃ r : ℝ, 0 < r ∧ piW ξ.1 x = r • uVec e1 e2 θ) ∧
      (∀ θ : ℝ, polarShadowCurve K ξ.1 e1 e2 θ ∈ shadowBoundary K ξ.1 ∧
        piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) = polarShadowProj K ξ.1 e1 e2 θ)) ∧
    (∀ {C : Set R3}, IsConvexBody C → (∀ x : R3, x ∈ C ↔ -x ∈ C) → (0 : R3) ∈ interior C →
      ∀ {η : ℝ → R3} {α β : ℝ}, IsSimpleClosedParam (shadowBoundary K ξ.1) η α β →
        shadowBoundaryLength C K ξ = cLength C η α β) := by
  dsimp only
  let D : Set (Perp ξ.1) := projPlane K ξ.1
  have hD : IsConvexBody D := (projPlane_isConvexBody hK ξ).1
  have h0D : (0 : Perp ξ.1) ∈ interior D := (obs_outside_shadow hK ξ).2.2.1 h0
  have h0nhds : D ∈ 𝓝 (0 : Perp ξ.1) := mem_interior_iff_mem_nhds.mp h0D
  have hDabs : Absorbent ℝ D := absorbent_nhds_zero h0nhds
  have hsb_eq := shadowBoundary_eq_frontier_inter_preimage hK ξ
  have hsb_closed : IsClosed (shadowBoundary K ξ.1) := by
    rw [hsb_eq]
    exact isClosed_frontier.inter (isClosed_frontier.preimage (piW ξ.1).continuous)
  have hsb_comp : IsCompact (shadowBoundary K ξ.1) :=
    hK.isCompact.of_isClosed_subset hsb_closed fun x hx =>
      (convexBody_frontier_eq hK ▸ hx.1).1
  have instBoundary : CompactSpace (shadowBoundary K ξ.1) :=
    isCompact_iff_compactSpace.mp hsb_comp
  have hsb_proj_fr : ∀ x : shadowBoundary K ξ.1, piW ξ.1 x.1 ∈ frontier D := fun x => by
    let y : R3 := x.1
    have hx_mem : y ∈ shadowBoundary K ξ.1 := x.2
    rw [hsb_eq] at hx_mem
    exact hx_mem.2
  let f : shadowBoundary K ξ.1 → frontier D := fun x => ⟨piW ξ.1 x.1, hsb_proj_fr x⟩
  have hf_cont : Continuous f := ((piW ξ.1).continuous.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
      have huniq := shadowBoundary_fiber_unique hK hξ (hsb_proj_fr ⟨x₁, hx₁⟩)
      have hx₁K : x₁ ∈ K := (convexBody_frontier_eq hK ▸ hx₁.1).1
      have hx₂K : x₂ ∈ K := (convexBody_frontier_eq hK ▸ hx₂.1).1
      exact Subtype.ext (huniq.unique ⟨hx₁K, rfl⟩ ⟨hx₂K, (congrArg Subtype.val hfeq).symm⟩)
    · rintro ⟨z, hz⟩
      obtain ⟨x, ⟨hxK, hpx⟩, _⟩ := shadowBoundary_fiber_unique hK hξ hz
      have hxfr : x ∈ frontier K := by
        rw [convexBody_frontier_eq hK]
        refine ⟨hxK, fun hxint => hz.2 ?_⟩
        rw [← piW_image_interior_eq hK ξ]
        exact ⟨x, hxint, hpx⟩
      have hxsb : x ∈ shadowBoundary K ξ.1 := by
        rw [hsb_eq]
        refine ⟨hxfr, ?_⟩
        change piW ξ.1 x ∈ frontier D
        rwa [hpx]
      exact ⟨⟨x, hxsb⟩, Subtype.ext hpx⟩
  let homeoProj : shadowBoundary K ξ.1 ≃ₜ frontier D :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  obtain ⟨R₀, hR₀⟩ := hD.isBounded.subset_closedBall (0 : Perp ξ.1)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD_ball : D ⊆ Metric.closedBall (0 : Perp ξ.1) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hg_pos : ∀ {z : Perp ξ.1}, z ≠ 0 → 0 < gauge D z := fun {z} hz =>
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hz) hR_pos)
      (le_gauge_of_subset_closedBall hDabs hR_pos.le hD_ball)
  have hg_cont : Continuous (gauge D) := continuous_gauge hD.convex h0nhds
  have hrad_fr : ∀ {u : Perp ξ.1}, u ≠ 0 → (gauge D u)⁻¹ • u ∈ frontier D := by
    intro u hu
    have hpos := hg_pos hu
    have hgeq : gauge D ((gauge D u)⁻¹ • u) = 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    exact (gauge_eq_one_iff_mem_frontier hD.convex h0nhds).mp hgeq
  have hfr_ne0 : ∀ {z : Perp ξ.1}, z ∈ frontier D → z ≠ 0 :=
    fun hz h0eq => hz.2 (h0eq.symm ▸ h0D)
  let radTo : Metric.sphere (0 : Perp ξ.1) 1 → frontier D := fun u =>
    ⟨(gauge D u.1)⁻¹ • u.1, hrad_fr (by
      intro h0
      have := mem_sphere_zero_iff_norm.mp u.2
      rw [h0, norm_zero] at this
      norm_num at this)⟩
  let radInv : frontier D → Metric.sphere (0 : Perp ξ.1) 1 := fun z =>
    ⟨‖z.1‖⁻¹ • z.1, by
      have hpos : 0 < ‖z.1‖ := norm_pos_iff.mpr (hfr_ne0 z.2)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
  have homeoRad_left : Function.LeftInverse radInv radTo := by
    intro u
    apply Subtype.ext
    have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hu_ne : u.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hpos : 0 < (gauge D u.1)⁻¹ := inv_pos.mpr (hg_pos hu_ne)
    change ‖(gauge D u.1)⁻¹ • u.1‖⁻¹ • ((gauge D u.1)⁻¹ • u.1) = u.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hu_norm, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ (hg_pos hu_ne).ne', one_smul]
  have homeoRad_right : Function.RightInverse radInv radTo := by
    intro z
    apply Subtype.ext
    have hz_ne : z.1 ≠ 0 := hfr_ne0 z.2
    have hpos : 0 < ‖z.1‖ := norm_pos_iff.mpr hz_ne
    have hgz : gauge D z.1 = 1 := (gauge_eq_one_iff_mem_frontier hD.convex h0nhds).mpr z.2
    change (gauge D (‖z.1‖⁻¹ • z.1))⁻¹ • (‖z.1‖⁻¹ • z.1) = z.1
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, hgz, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  let homeoRad : Metric.sphere (0 : Perp ξ.1) 1 ≃ₜ frontier D :=
    { toFun := radTo
      invFun := radInv
      left_inv := homeoRad_left
      right_inv := homeoRad_right
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hinv : Continuous (fun u : Metric.sphere (0 : Perp ξ.1) 1 => (gauge D u.1)⁻¹) := by
          refine (hg_cont.comp continuous_subtype_val).inv₀ fun u => (hg_pos ?_).ne'
          intro h0
          have := mem_sphere_zero_iff_norm.mp u.2
          rw [h0, norm_zero] at this
          norm_num at this
        exact hinv.smul continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hinv : Continuous (fun z : frontier D => ‖z.1‖⁻¹) :=
          (continuous_subtype_val.norm).inv₀ fun z => norm_ne_zero_iff.mpr (hfr_ne0 z.2)
        exact hinv.smul continuous_subtype_val }
  have hpolar_all : ∀ (e1 e2 : Perp ξ.1), IsOrthonormalPair e1 e2 →
      Continuous (polarShadowCurve K ξ.1 e1 e2) ∧
      IsSimpleClosedParam (shadowBoundary K ξ.1) (polarShadowCurve K ξ.1 e1 e2) 0 (2 * Real.pi) ∧
      (∀ θ : ℝ, ∃! x : R3, x ∈ shadowBoundary K ξ.1 ∧
        ∃ r : ℝ, 0 < r ∧ piW ξ.1 x = r • uVec e1 e2 θ) ∧
      (∀ θ : ℝ, polarShadowCurve K ξ.1 e1 e2 θ ∈ shadowBoundary K ξ.1 ∧
        piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) = polarShadowProj K ξ.1 e1 e2 θ) := by
    intro e1 e2 he
    have hu_ne : ∀ θ, uVec e1 e2 θ ≠ 0 := fun θ h0 => by
      have := norm_uVec_perp he θ; rw [h0, norm_zero] at this; norm_num at this
    have hproj_fr : ∀ θ, polarShadowProj K ξ.1 e1 e2 θ ∈ frontier D := fun θ =>
      hrad_fr (hu_ne θ)
    have hcurve_prop : ∀ θ, polarShadowCurve K ξ.1 e1 e2 θ ∈ K ∧
        piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) = polarShadowProj K ξ.1 e1 e2 θ := fun θ =>
      Classical.epsilon_spec (shadowBoundary_fiber_unique hK hξ (hproj_fr θ)).exists
    have hcurve_sb : ∀ θ, polarShadowCurve K ξ.1 e1 e2 θ ∈ shadowBoundary K ξ.1 ∧
        piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) = polarShadowProj K ξ.1 e1 e2 θ := by
      intro θ
      have hfrK : polarShadowCurve K ξ.1 e1 e2 θ ∈ frontier K := by
        rw [convexBody_frontier_eq hK]
        refine ⟨(hcurve_prop θ).1, fun hint => (hproj_fr θ).2 ?_⟩
        rw [← piW_image_interior_eq hK ξ]
        exact ⟨_, hint, (hcurve_prop θ).2⟩
      refine ⟨?_, (hcurve_prop θ).2⟩
      rw [hsb_eq]
      refine ⟨hfrK, ?_⟩
      change piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) ∈ frontier D
      rw [(hcurve_prop θ).2]
      exact hproj_fr θ
    have hproj_cont : Continuous (polarShadowProj K ξ.1 e1 e2) := by
      unfold polarShadowProj
      have hu_cont : Continuous (uVec e1 e2) :=
        (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
      exact ((hg_cont.comp hu_cont).inv₀ fun θ => (hg_pos (hu_ne θ)).ne').smul hu_cont
    have hcurve_eq : polarShadowCurve K ξ.1 e1 e2 =
        fun θ => (homeoProj.symm ⟨polarShadowProj K ξ.1 e1 e2 θ, hproj_fr θ⟩).1 := by
      funext θ
      have h1 := hcurve_sb θ
      have h2 : homeoProj ⟨polarShadowCurve K ξ.1 e1 e2 θ, h1.1⟩ =
          ⟨polarShadowProj K ξ.1 e1 e2 θ, hproj_fr θ⟩ := Subtype.ext h1.2
      have h3 := congrArg homeoProj.symm h2
      rw [Homeomorph.symm_apply_apply] at h3
      exact congrArg Subtype.val h3
    have hcurve_cont : Continuous (polarShadowCurve K ξ.1 e1 e2) := by
      rw [hcurve_eq]
      exact continuous_subtype_val.comp
        (homeoProj.symm.continuous.comp (hproj_cont.subtype_mk hproj_fr))
    have hper : polarShadowCurve K ξ.1 e1 e2 0 = polarShadowCurve K ξ.1 e1 e2 (2 * Real.pi) := by
      have hp0 : polarShadowProj K ξ.1 e1 e2 0 = polarShadowProj K ξ.1 e1 e2 (2 * Real.pi) := by
        simp [polarShadowProj, uVec]
      exact (shadowBoundary_fiber_unique hK hξ (hproj_fr 0)).unique (hcurve_prop 0)
        ⟨(hcurve_prop (2 * Real.pi)).1, (hcurve_prop (2 * Real.pi)).2.trans hp0.symm⟩
    have hbij_u := exists_unique_angle_Ico_uVec he
    have hbij_curve : Set.BijOn (polarShadowCurve K ξ.1 e1 e2)
        (Set.Ico 0 (2 * Real.pi)) (shadowBoundary K ξ.1) := by
      refine ⟨fun θ _ => (hcurve_sb θ).1, ?_, ?_⟩
      · intro θ₁ hθ₁ θ₂ hθ₂ heq
        have hproj_eq : polarShadowProj K ξ.1 e1 e2 θ₁ = polarShadowProj K ξ.1 e1 e2 θ₂ :=
          (hcurve_prop θ₁).2.symm.trans ((congrArg (piW ξ.1) heq).trans (hcurve_prop θ₂).2)
        have hu1_sph : uVec e1 e2 θ₁ ∈ Metric.sphere (0 : Perp ξ.1) 1 := hbij_u.mapsTo hθ₁
        have hu2_sph : uVec e1 e2 θ₂ ∈ Metric.sphere (0 : Perp ξ.1) 1 := hbij_u.mapsTo hθ₂
        have hrad_eq : radTo ⟨uVec e1 e2 θ₁, hu1_sph⟩ = radTo ⟨uVec e1 e2 θ₂, hu2_sph⟩ :=
          Subtype.ext hproj_eq
        have hu_eq : uVec e1 e2 θ₁ = uVec e1 e2 θ₂ :=
          congrArg Subtype.val (homeoRad.injective hrad_eq)
        exact hbij_u.injOn hθ₁ hθ₂ hu_eq
      · intro x hx
        have hpx_fr : piW ξ.1 x ∈ frontier D := hsb_proj_fr ⟨x, hx⟩
        let u_sph : Metric.sphere (0 : Perp ξ.1) 1 := radInv ⟨piW ξ.1 x, hpx_fr⟩
        obtain ⟨θ, hθ, hθeq⟩ := hbij_u.surjOn u_sph.2
        have hz_eq : polarShadowProj K ξ.1 e1 e2 θ = piW ξ.1 x := by
          unfold polarShadowProj
          rw [hθeq]
          exact congrArg Subtype.val (homeoRad_right ⟨piW ξ.1 x, hpx_fr⟩)
        refine ⟨θ, hθ, ?_⟩
        exact (shadowBoundary_fiber_unique hK hξ hpx_fr).unique
          ⟨(hcurve_prop θ).1, (hcurve_prop θ).2.trans hz_eq⟩
          ⟨(convexBody_frontier_eq hK ▸ hx.1).1, rfl⟩
    have hray_uniq : ∀ θ : ℝ, ∃! x : R3, x ∈ shadowBoundary K ξ.1 ∧
        ∃ r : ℝ, 0 < r ∧ piW ξ.1 x = r • uVec e1 e2 θ := by
      intro θ
      refine ⟨polarShadowCurve K ξ.1 e1 e2 θ,
        ⟨(hcurve_sb θ).1, (gauge D (uVec e1 e2 θ))⁻¹, inv_pos.mpr (hg_pos (hu_ne θ)),
          (hcurve_sb θ).2⟩, ?_⟩
      rintro y ⟨hysb, r, hr, hy_ray⟩
      have hy_frD : piW ξ.1 y ∈ frontier D := hsb_proj_fr ⟨y, hysb⟩
      have hgy : gauge D (piW ξ.1 y) = 1 :=
        (gauge_eq_one_iff_mem_frontier hD.convex h0nhds).mpr hy_frD
      rw [hy_ray, gauge_smul_of_nonneg hr.le, smul_eq_mul] at hgy
      have hr_eq : r = (gauge D (uVec e1 e2 θ))⁻¹ :=
        eq_inv_of_mul_eq_one_left hgy
      have hy_proj : piW ξ.1 y = polarShadowProj K ξ.1 e1 e2 θ := by
        rw [hy_ray, hr_eq]; rfl
      exact (shadowBoundary_fiber_unique hK hξ (hproj_fr θ)).unique
        ⟨(convexBody_frontier_eq hK ▸ hysb.1).1, hy_proj⟩ (hcurve_prop θ)
    exact ⟨hcurve_cont, ⟨by positivity, hcurve_cont.continuousOn, hper, hbij_curve⟩,
      hray_uniq, hcurve_sb⟩
  refine ⟨hsb_comp, ⟨homeoProj, fun _ => rfl⟩, ⟨homeoProj.trans homeoRad.symm⟩,
    hpolar_all, ?_⟩
  intro C hC hC_symm h0C η α β hη
  have hcanon := (hpolar_all (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)).2.1
  exact cLength_eq_of_isSimpleClosedParam hC hC_symm h0C hcanon hη

end

end Hadwiger3D

end

/- AppendixA2 John -/
section

open Set Metric Finset Filter
open scoped Topology

namespace Hadwiger3D

noncomputable section

def IsInJohnPosition (Δ : Set R3) : Prop :=
  unitBall ⊆ Δ ∧ ∀ M : Mat3, matApply M '' unitBall ⊆ Δ → |matDet M| ≤ 1

lemma isConvexBody_image_linearEquiv {K : Set R3} (hK : IsConvexBody K) (A : R3 ≃L[ℝ] R3) :
    IsConvexBody (A '' K) := by
  refine ⟨hK.isCompact.image A.continuous, hK.convex.linear_image A.toLinearMap, ?_⟩
  change (interior (A.toHomeomorph '' K)).Nonempty
  rw [← A.toHomeomorph.image_interior]
  exact hK.interior_nonempty.image A.toHomeomorph

lemma isConvexBody_image_affine {K : Set R3} (hK : IsConvexBody K) (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsConvexBody ((fun x => A x + b) '' K) := by
  let e : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)
  have he : (fun x => A x + b) = e := rfl
  refine ⟨hK.isCompact.image e.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c d hc hd hcd
    refine ⟨c • x + d • y, hK.convex hx hy hc hd hcd, ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hb : c • b + d • b = b := by rw [← add_smul, hcd, one_smul]
    calc c • A x + d • A y + b
        = c • A x + d • A y + (c • b + d • b) := by rw [hb]
      _ = c • A x + c • b + (d • A y + d • b) := by abel
  · rw [he, ← e.image_interior]
    exact hK.interior_nonempty.image e

theorem exists_john_position {Δ : Set R3} (hΔ : IsConvexBody Δ) (h0 : (0 : R3) ∈ interior Δ) :
    ∃ M : R3 ≃L[ℝ] R3, IsInJohnPosition (M.symm '' Δ) := by
  let ℳ : Set Mat3 := {M : Mat3 | matApply M '' unitBall ⊆ Δ}
  have hℳ_closed : IsClosed ℳ := by
    have hEq : ℳ = ⋂ x ∈ unitBall, (fun M : Mat3 => matApply M x) ⁻¹' Δ := by
      ext M; simp [ℳ, Set.subset_def]
    rw [hEq]
    exact isClosed_biInter fun x _ => hΔ.isClosed.preimage (continuous_matApply_fst x)
  have hℳ_bdd : Bornology.IsBounded ℳ := by
    rcases hΔ.isBounded.subset_closedBall (0 : R3) with ⟨R₀, hR₀⟩
    have hR₀_nonneg : 0 ≤ R₀ := by
      have := hR₀ (interior_subset h0)
      rwa [Metric.mem_closedBall, dist_zero_right, norm_zero] at this
    refine (Metric.isBounded_closedBall (x := (0 : Mat3)) (r := 3 * R₀)).subset fun M hM => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i j : Fin 3, |M (i, j)| ≤ R₀ := by
      intro i j
      let ej : R3 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hej_norm : ‖ej‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        change Real.sqrt (∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2) = 1
        rw [hsum, Real.sqrt_one]
      have hej_mem : ej ∈ unitBall := by
        rw [unitBall, Metric.mem_closedBall, dist_zero_right, hej_norm]
      have hMej_norm : ‖matApply M ej‖ ≤ R₀ := by
        have := hR₀ (hM ⟨ej, hej_mem, rfl⟩)
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hval : (matApply M ej) i = M (i, j) := by
        rw [matApply_apply_coord, Finset.sum_eq_single j]
        · change M (i, j) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j = M (i, j); simp
        · intro k _ hkj
          change M (i, k) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k = 0
          simp [Pi.single_eq_of_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc |M (i, j)| = |(matApply M ej) i| := by rw [hval]
        _ ≤ ‖matApply M ej‖ := PiLp.norm_apply_le (matApply M ej) i
        _ ≤ R₀ := hMej_norm
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2 ≤ (3 * R₀) ^ 2 := by
      calc ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2
          ≤ ∑ _p : Fin 3 × Fin 3, R₀ ^ 2 := Finset.sum_le_sum fun p _ => by
              rw [Real.norm_eq_abs]; have := hcoord p.1 p.2; nlinarith [abs_nonneg (M p)]
        _ = (3 * R₀) ^ 2 := by simp; ring
    calc Real.sqrt (∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2)
        ≤ Real.sqrt ((3 * R₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 3 * R₀ := Real.sqrt_sq (by linarith)
  have hℳ_comp : IsCompact ℳ := Metric.isCompact_of_isClosed_isBounded hℳ_closed hℳ_bdd
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_mem : r₁ • matOne ∈ ℳ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    apply hr₀_ball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos]
    rw [unitBall, Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [r₁]
    nlinarith [norm_nonneg x]
  obtain ⟨Mstar, hMstar_mem, hMstar_max⟩ :=
    hℳ_comp.exists_isMaxOn ⟨r₁ • matOne, hr₁_mem⟩
      (continuous_abs.comp continuous_matDet).continuousOn
  have hdet_pos : 0 < |matDet Mstar| := by
    have h1 : |matDet (r₁ • matOne)| ≤ |matDet Mstar| := hMstar_max hr₁_mem
    rw [matDet_smul, matDet_matOne, mul_one, abs_of_pos (by positivity : 0 < r₁ ^ 3)] at h1
    exact lt_of_lt_of_le (by positivity) h1
  let M : R3 ≃L[ℝ] R3 := matEquiv Mstar (abs_pos.mp hdet_pos)
  refine ⟨M, ?_, ?_⟩
  · intro x hx
    exact ⟨M x, hMstar_mem ⟨x, hx, rfl⟩, M.symm_apply_apply x⟩
  · intro T hT
    have hMT_mem : ofMat (toMat Mstar * toMat T) ∈ ℳ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [matApply_mul]
      rcases hT ⟨x, hx, rfl⟩ with ⟨y, hy, hyEq⟩
      have : matApply Mstar (matApply T x) = y := by
        change M (matApply T x) = y
        rw [← hyEq, M.apply_symm_apply]
      rwa [this]
    have hle : |matDet (ofMat (toMat Mstar * toMat T))| ≤ |matDet Mstar| := hMstar_max hMT_mem
    rw [matDet_mul, abs_mul] at hle
    nlinarith

lemma minkowskiNorm_le_norm_of_unitBall_subset {Δ : Set R3}
    (hΔ : IsConvexBody Δ) (hB : unitBall ⊆ Δ) (x : R3) :
    minkowskiNorm Δ x ≤ ‖x‖ := by
  have h0 : (0 : R3) ∈ interior Δ :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans hB,
      isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  by_cases hx0 : x = 0
  · subst hx0
    unfold minkowskiNorm
    rw [gauge_zero, norm_zero]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu_mem : ‖x‖⁻¹ • x ∈ Δ := hB (by
      rw [unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])
    have hg_le : minkowskiNorm Δ (‖x‖⁻¹ • x) ≤ 1 := (mem_iff_gauge_le_one hΔ h0 _).mp hu_mem
    unfold minkowskiNorm at hg_le ⊢
    rw [convexBody_gauge_smul_of_nonneg Δ (inv_nonneg.mpr hpos.le)] at hg_le
    have := mul_le_mul_of_nonneg_left hg_le hpos.le
    rwa [ ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at this

theorem contact_nonempty_of_john_position {Δ : Set R3}
    (hΔ : IsConvexBody Δ) (hJohn : IsInJohnPosition Δ) :
    IsCompact (Metric.sphere (0 : R3) 1 ∩ frontier Δ) ∧
    (Metric.sphere (0 : R3) 1 ∩ frontier Δ).Nonempty := by
  have h0 : (0 : R3) ∈ interior Δ :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans hJohn.1,
      isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hcomp : IsCompact (Metric.sphere (0 : R3) 1 ∩ frontier Δ) :=
    (isCompact_sphere (0 : R3) 1).inter_right isClosed_frontier
  refine ⟨hcomp, ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hS2_int : Metric.sphere (0 : R3) 1 ⊆ interior Δ := by
    intro u hu
    have huΔ : u ∈ Δ := hJohn.1 (Metric.sphere_subset_closedBall hu)
    by_contra hnot_int
    have hu_fr : u ∈ frontier Δ := by
      rw [convexBody_frontier_eq hΔ]; exact ⟨huΔ, hnot_int⟩
    have hmem : u ∈ Metric.sphere (0 : R3) 1 ∩ frontier Δ := ⟨hu, hu_fr⟩
    rw [hemp] at hmem
    exact hmem
  have hS2_ne : (Metric.sphere (0 : R3) 1).Nonempty :=
    ⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp⟩
  have hg_cont : Continuous (minkowskiNorm Δ) := convexBody_gauge_continuous hΔ h0
  obtain ⟨u₀, hu₀_sph, hu₀_max⟩ :=
    (isCompact_sphere (0 : R3) 1).exists_isMaxOn hS2_ne hg_cont.continuousOn
  let m₀ : ℝ := minkowskiNorm Δ u₀
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0eq
    have h1 := mem_sphere_zero_iff_norm.mp hu₀_sph
    rw [h0eq, norm_zero] at h1; norm_num at h1
  have hm₀_pos : 0 < m₀ := gauge_pos_of_ne_zero hΔ h0 hu₀_ne
  have hm₀_lt1 : m₀ < 1 := (mem_interior_iff_gauge_lt_one hΔ h0 u₀).mp (hS2_int hu₀_sph)
  have hinv_gt1 : 1 < m₀⁻¹ := one_lt_inv₀ hm₀_pos |>.mpr hm₀_lt1
  have hscale_sub : matApply (m₀⁻¹ • matOne) '' unitBall ⊆ Δ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    by_cases hx0 : x = 0
    · rw [hx0, smul_zero]; exact interior_subset h0
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_le1 : ‖x‖ ≤ 1 := by rwa [unitBall, Metric.mem_closedBall, dist_zero_right] at hx
      let u : R3 := ‖x‖⁻¹ • x
      have hu_sph : u ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hu_le : minkowskiNorm Δ u ≤ m₀ := hu₀_max hu_sph
      have hxeq : m₀⁻¹ • x = (m₀⁻¹ * ‖x‖) • u := by
        dsimp only [u]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hx_pos.ne', mul_one]
      refine (mem_iff_gauge_le_one hΔ h0 _).mpr ?_
      rw [hxeq]
      unfold minkowskiNorm at hu_le
      rw [convexBody_gauge_smul_of_nonneg Δ (mul_nonneg (inv_nonneg.mpr hm₀_pos.le) hx_pos.le)]
      have hgu_nn : 0 ≤ gauge Δ u := gauge_nonneg u
      calc (m₀⁻¹ * ‖x‖) * gauge Δ u
          ≤ (m₀⁻¹ * 1) * m₀ := by gcongr
        _ = 1 := by rw [mul_one, inv_mul_cancel₀ hm₀_pos.ne']
  have hdet_le := hJohn.2 (m₀⁻¹ • matOne) hscale_sub
  rw [matDet_smul, matDet_matOne, mul_one,
    abs_of_pos (pow_pos (inv_pos.mpr hm₀_pos) 3)] at hdet_le
  have hsq : 1 < (m₀⁻¹) ^ 2 := by nlinarith
  have hcube : 1 < (m₀⁻¹) ^ 3 := by nlinarith
  linarith

theorem contact_abs_inner_le_one {Δ : Set R3}
    (hΔ : IsConvexBody Δ) (hΔ_symm : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ) (hB : unitBall ⊆ Δ)
    {v : R3} (hv_norm : ‖v‖ = 1) (hv_fr : v ∈ frontier Δ) :
    ∀ x ∈ Δ, |inner ℝ v x| ≤ 1 := by
  obtain ⟨n, hn_norm, hn_le, _⟩ := lemma_supporting_hyperplane hΔ hv_fr
  have hn_mem : n ∈ Δ := hB (by rw [unitBall, Metric.mem_closedBall, dist_zero_right, hn_norm])
  have h1 : (1 : ℝ) ≤ inner ℝ n v := by
    have h := hn_le n hn_mem
    rwa [real_inner_self_eq_norm_sq, hn_norm, one_pow] at h
  have h2 : inner ℝ n v ≤ 1 := by
    calc inner ℝ n v ≤ ‖n‖ * ‖v‖ := real_inner_le_norm n v
      _ = 1 := by rw [hn_norm, hv_norm, mul_one]
  have hnv_eq : inner ℝ n v = 1 := le_antisymm h2 h1
  have hnv : n = v := by
    have hsq : ‖n - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hn_norm, hv_norm, hnv_eq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rw [hnv] at hn_le
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
  intro x hx
  have hpos : inner ℝ v x ≤ 1 := hvv ▸ hn_le x hx
  have hneg : -inner ℝ v x ≤ 1 := by
    have h := hn_le (-x) ((hΔ_symm x).mp hx)
    rwa [inner_neg_right, hvv] at h
  exact abs_le.mpr ⟨by linarith, hpos⟩

theorem one_third_symOne_mem_convexHull_contact {Δ : Set R3}
    (hΔ : IsConvexBody Δ) (hJohn : IsInJohnPosition Δ) :
    (1 / 3 : ℝ) • symOne ∈
      convexHull ℝ (symRankOne '' (Metric.sphere (0 : R3) 1 ∩ frontier Δ)) := by
  have h0 : (0 : R3) ∈ interior Δ :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans hJohn.1,
      isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  let C : Set R3 := Metric.sphere (0 : R3) 1 ∩ frontier Δ
  obtain ⟨hC_comp, hC_ne⟩ := contact_nonempty_of_john_position hΔ hJohn
  let ℋ : Set Sym3 := convexHull ℝ (symRankOne '' C)
  have hℋ_comp : IsCompact ℋ :=
    MathlibExt.Analysis.Convex.Straszewicz.IsCompact.convexHull_of_compact
      (hC_comp.image continuous_symRankOne)
  have hℋ_ne : ℋ.Nonempty := (hC_ne.image symRankOne).mono (subset_convexHull ℝ _)
  have hℋ_conv : Convex ℝ ℋ := convex_convexHull ℝ _
  by_contra hnotmem
  obtain ⟨q₀, _, _, hW_ne, hW_sep⟩ :=
    lemma_separation_closest_point hℋ_ne hℋ_comp.isClosed hℋ_conv hnotmem
  set W : Sym3 := (1 / 3 : ℝ) • symOne - q₀
  have hW_trace_bound : ∀ X ∈ ℋ,
      (toMat W.1 * toMat X.1).trace ≤ (1 / 3 : ℝ) * symTraceLin W - ‖W‖ ^ 2 := by
    intro X hX
    have h := hW_sep X hX
    rw [inner_sym3_eq_trace_mul] at h
    have hrhs : inner ℝ W ((1 / 3 : ℝ) • symOne) = (1 / 3 : ℝ) * symTraceLin W := by
      change inner ℝ W.1 ((1 / 3 : ℝ) • matOne) = (1 / 3 : ℝ) * matTrace W.1
      rw [real_inner_smul_right, inner_mat3_matOne]
    rwa [hrhs] at h
  let δ : ℝ := (1 / 2 : ℝ) * ‖W‖ ^ 2
  have hW_norm_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let H : Sym3 := W - ((1 / 3 : ℝ) * symTraceLin W - δ) • symOne
  have htr_H : symTraceLin H = 3 * δ := by
    dsimp only [H]
    rw [map_sub, map_smul, symTrace_symOne, smul_eq_mul]
    ring
  have hH_ne : H ≠ 0 := by
    intro h0eq
    rw [h0eq, map_zero] at htr_H
    linarith
  have hH_norm_pos : 0 < ‖H‖ := norm_pos_iff.mpr hH_ne
  have hH_on_C : ∀ v ∈ C, inner ℝ v (matApply H.1 v) ≤ -δ := by
    intro v hv
    have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv.1
    have hv_ℋ : symRankOne v ∈ ℋ := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    have htr_Wv : (toMat W.1 * toMat (symRankOne v).1).trace ≤
        (1 / 3 : ℝ) * symTraceLin W - ‖W‖ ^ 2 := hW_trace_bound _ hv_ℋ
    rw [← inner_sym3_symRankOne]
    have hexp : inner ℝ H (symRankOne v) =
        (toMat W.1 * toMat (symRankOne v).1).trace -
          ((1 / 3 : ℝ) * symTraceLin W - δ) * inner ℝ symOne (symRankOne v) := by
      rw [← inner_sym3_eq_trace_mul]
      change inner ℝ (W.1 - ((1 / 3 : ℝ) * symTraceLin W - δ) • symOne.1) (rankOne v) =
        inner ℝ W.1 (rankOne v) - ((1 / 3 : ℝ) * symTraceLin W - δ) * inner ℝ symOne.1 (rankOne v)
      rw [inner_sub_left, real_inner_smul_left]
    rw [hexp]
    have h1 : inner ℝ symOne (symRankOne v) = 1 := by
      rw [real_inner_comm, inner_sym3_symOne, symTrace_symRankOne, hv_norm, one_pow]
    rw [h1, mul_one]
    dsimp only [δ] at *
    linarith
  let U : Set R3 := {u ∈ Metric.sphere (0 : R3) 1 | inner ℝ u (matApply H.1 u) < -δ / 2}
  let F : Set R3 := Metric.sphere (0 : R3) 1 \ U
  have hC_sub_U : C ⊆ U := fun v hv => ⟨hv.1, lt_of_le_of_lt (hH_on_C v hv) (by linarith)⟩
  have hU_pert : ∀ u ∈ U, ∀ ε : ℝ, 0 < ε → ε ≤ δ / ‖H‖ ^ 2 →
      matApply (matOne + ε • H.1) u ∈ Δ := by
    intro u ⟨hu_sph, hu_lt⟩ ε hε_pos hε_le
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
    have hHu_le : ‖matApply H.1 u‖ ≤ ‖H‖ := norm_matApply_sym3_le H hu_norm
    have hHu_sq : ‖matApply H.1 u‖ ^ 2 ≤ ‖H‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (matApply H.1 u), norm_nonneg H]) hHu_le
    have hεH_le : ε * ‖H‖ ^ 2 ≤ δ := by
      have := mul_le_mul_of_nonneg_right hε_le (sq_nonneg ‖H‖)
      rwa [div_mul_cancel₀ _ (pow_pos hH_norm_pos 2).ne'] at this
    have hsq : ‖matApply (matOne + ε • H.1) u‖ ^ 2 < 1 := by
      rw [matApply_add, matApply_matOne, matApply_smul, norm_add_sq_real,
        inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hu_norm, one_pow, mul_pow]
      calc 1 + 2 * (ε * inner ℝ u (matApply H.1 u)) + ε ^ 2 * ‖matApply H.1 u‖ ^ 2
          < 1 + 2 * (ε * (-δ / 2)) + ε ^ 2 * ‖H‖ ^ 2 := by nlinarith
        _ = 1 - ε * δ + ε * (ε * ‖H‖ ^ 2) := by ring
        _ ≤ 1 - ε * δ + ε * δ := by nlinarith
        _ = 1 := by ring
    have hnorm_le1 : ‖matApply (matOne + ε • H.1) u‖ ≤ 1 := by
      nlinarith [norm_nonneg (matApply (matOne + ε • H.1) u)]
    exact hJohn.1 (by rwa [unitBall, Metric.mem_closedBall, dist_zero_right])
  have hF_eq : F = Metric.sphere (0 : R3) 1 ∩ {u : R3 | -δ / 2 ≤ inner ℝ u (matApply H.1 u)} := by
    ext u
    simp only [F, U, Set.mem_sdiff, Set.mem_inter_iff, mem_ofPred_eq, not_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
  have hF_comp : IsCompact F := by
    rw [hF_eq]
    exact (isCompact_sphere (0 : R3) 1).inter_right
      (isClosed_le continuous_const (continuous_id.inner (𝕜 := ℝ) (matApply H.1).continuous))
  have hF_sub_int : F ⊆ interior Δ := by
    intro u hu
    have hu_sph : u ∈ Metric.sphere (0 : R3) 1 := hu.1
    have hu_Δ : u ∈ Δ := hJohn.1 (Metric.sphere_subset_closedBall hu_sph)
    by_contra hnot_int
    have hu_C : u ∈ C := ⟨hu_sph, by rw [convexBody_frontier_eq hΔ]; exact ⟨hu_Δ, hnot_int⟩⟩
    exact hu.2 (hC_sub_U hu_C)
  have hF_pert : ∃ ε_F : ℝ, 0 < ε_F ∧ ∀ u ∈ F, ∀ ε : ℝ, 0 < ε → ε ≤ ε_F →
      matApply (matOne + ε • H.1) u ∈ Δ := by
    by_cases hF_ne : F.Nonempty
    · obtain ⟨u_m, hu_m_F, hu_m_max⟩ :=
        hF_comp.exists_isMaxOn hF_ne (convexBody_gauge_continuous hΔ h0).continuousOn
      let m : ℝ := minkowskiNorm Δ u_m
      have hm_lt1 : m < 1 :=
        (mem_interior_iff_gauge_lt_one hΔ h0 u_m).mp (hF_sub_int hu_m_F)
      refine ⟨(1 - m) / ‖H‖, div_pos (sub_pos.mpr hm_lt1) hH_norm_pos, ?_⟩
      intro u huF ε hε_pos hε_le
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp huF.1
      have hHu_le : ‖matApply H.1 u‖ ≤ ‖H‖ := norm_matApply_sym3_le H hu_norm
      have hg_u : minkowskiNorm Δ u ≤ m := hu_m_max huF
      have hg_Hu : minkowskiNorm Δ (matApply H.1 u) ≤ ‖H‖ :=
        (minkowskiNorm_le_norm_of_unitBall_subset hΔ hJohn.1 _).trans hHu_le
      have hεH_le : ε * ‖H‖ ≤ 1 - m := by
        have := mul_le_mul_of_nonneg_right hε_le hH_norm_pos.le
        rwa [div_mul_cancel₀ _ hH_norm_pos.ne'] at this
      refine (mem_iff_gauge_le_one hΔ h0 _).mpr ?_
      rw [matApply_add, matApply_matOne, matApply_smul]
      unfold minkowskiNorm at hg_u hg_Hu
      calc gauge Δ (u + ε • matApply H.1 u)
          ≤ gauge Δ u + gauge Δ (ε • matApply H.1 u) := convexBody_gauge_add_le hΔ h0 _ _
        _ = gauge Δ u + ε * gauge Δ (matApply H.1 u) := by
            rw [convexBody_gauge_smul_of_nonneg Δ hε_pos.le]
        _ ≤ m + ε * ‖H‖ := by gcongr
        _ ≤ 1 := by linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
      exact ⟨1, zero_lt_one, fun u hu => (by rw [hF_ne] at hu; exact hu.elim)⟩
  obtain ⟨ε_F, hε_F_pos, hF_pert_spec⟩ := hF_pert
  let ε₁ : ℝ := min (δ / ‖H‖ ^ 2) ε_F
  have hε₁_pos : 0 < ε₁ := lt_min (div_pos hδ_pos (pow_pos hH_norm_pos 2)) hε_F_pos
  have hball_pert : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      matApply (matOne + ε • H.1) '' unitBall ⊆ Δ := by
    intro ε hε_pos hε_le
    have hS2_sub : ∀ u ∈ Metric.sphere (0 : R3) 1, matApply (matOne + ε • H.1) u ∈ Δ := by
      intro u hu_sph
      by_cases huU : u ∈ U
      · exact hU_pert u huU ε hε_pos (hε_le.trans (min_le_left _ _))
      · exact hF_pert_spec u ⟨hu_sph, huU⟩ ε hε_pos (hε_le.trans (min_le_right _ _))
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · rw [hx0, map_zero]; exact interior_subset h0
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_le1 : ‖x‖ ≤ 1 := by rwa [unitBall, Metric.mem_closedBall, dist_zero_right] at hx
      let u : R3 := ‖x‖⁻¹ • x
      have hu_sph : u ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hcomb : (1 - ‖x‖) • (0 : R3) + ‖x‖ • matApply (matOne + ε • H.1) u ∈ Δ :=
        hΔ.convex (interior_subset h0) (hS2_sub u hu_sph)
          (sub_nonneg.mpr hx_le1) hx_pos.le (sub_add_cancel 1 ‖x‖)
      rw [smul_zero, zero_add, ← map_smul] at hcomb
      have hxu : ‖x‖ • u = x := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      rwa [hxu] at hcomb
  obtain ⟨c₂, c₃, hdet_exp⟩ := matDet_one_add_smul_expansion H.1
  let B : ℝ := |c₂| + |c₃| + 1
  have hB_pos : 0 < B := by positivity
  have htr_H_mat : matTrace H.1 = 3 * δ := htr_H
  let ε : ℝ := min ε₁ (min 1 ((3 * δ) / (2 * B)))
  have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min one_pos (by positivity))
  have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_leB : ε ≤ (3 * δ) / (2 * B) := (min_le_right _ _).trans (min_le_right _ _)
  have hdet_gt1 : 1 < matDet (matOne + ε • H.1) := by
    rw [hdet_exp ε, htr_H_mat]
    have hrem : |ε ^ 2 * c₂ + ε ^ 3 * c₃| ≤ ε ^ 2 * B := by
      calc |ε ^ 2 * c₂ + ε ^ 3 * c₃|
          ≤ |ε ^ 2 * c₂| + |ε ^ 3 * c₃| := abs_add_le _ _
        _ = ε ^ 2 * |c₂| + ε ^ 3 * |c₃| := by
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos 2), abs_of_pos (pow_pos hε_pos 3)]
        _ ≤ ε ^ 2 * |c₂| + ε ^ 2 * |c₃| := by
            have : ε ^ 3 ≤ ε ^ 2 := by nlinarith
            gcongr
        _ ≤ ε ^ 2 * B := by dsimp only [B]; nlinarith
    have hrem_le : ε ^ 2 * B ≤ ε * (3 * δ / 2) := by
      have h1 : ε * B ≤ 3 * δ / 2 := by
        calc ε * B ≤ ((3 * δ) / (2 * B)) * B := mul_le_mul_of_nonneg_right hε_leB hB_pos.le
          _ = 3 * δ / 2 := by field_simp
      nlinarith
    have hlo : -(ε ^ 2 * B) ≤ ε ^ 2 * c₂ + ε ^ 3 * c₃ := (abs_le.mp hrem).1
    nlinarith
  have hdet_le1 := hJohn.2 (matOne + ε • H.1) (hball_pert ε hε_pos hε_le₁)
  linarith [le_abs_self (matDet (matOne + ε • H.1))]

theorem merge_antipodal_contacts {C : Set R3} (hC_unit : ∀ u ∈ C, ‖u‖ = 1) :
    ∀ (m : ℕ) (u : Fin m → R3) (w : Fin m → ℝ),
      (∀ i, u i ∈ C) →
      (∀ i, 0 < w i) →
      (∑ i, w i = 3) →
      (∑ i, w i • rankOne (u i) = matOne) →
      ∃ (r : ℕ) (v : Fin r → R3) (c : Fin r → ℝ),
        r ≤ m ∧
        (∀ s, v s ∈ C) ∧
        (∀ s t, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t)) ∧
        (∀ s, 0 < c s) ∧
        (∑ s, c s = 3) ∧
        (∑ s, c s • rankOne (v s) = matOne) := by
  classical
  intro m
  induction m with
  | zero =>
    intro u w _ _ hw_sum _
    simp at hw_sum
  | succ m ih =>
    intro u w hu hw_pos hw_sum hw_mat
    by_cases hpair : ∃ i j : Fin (m + 1), i ≠ j ∧ (u i = u j ∨ u i = -(u j))
    · obtain ⟨i₀, j₀, hij_ne, hcol⟩ := hpair
      have hrank_eq : rankOne (u j₀) = rankOne (u i₀) :=
        ((rankOne_eq_iff (hC_unit _ (hu i₀)) (hC_unit _ (hu j₀))).mpr hcol).symm
      obtain ⟨k₀, hk₀⟩ : ∃ k : Fin m, j₀.succAbove k = i₀ :=
        Fin.exists_succAbove_eq hij_ne
      let u' : Fin m → R3 := fun k => u (j₀.succAbove k)
      let w' : Fin m → ℝ := fun k => w (j₀.succAbove k) + if k = k₀ then w j₀ else 0
      have hu' : ∀ k, u' k ∈ C := fun k => hu (j₀.succAbove k)
      have hw'_pos : ∀ k, 0 < w' k := fun k => by
        dsimp only [w']
        split_ifs
        · linarith [hw_pos (j₀.succAbove k), hw_pos j₀]
        · rw [add_zero]; exact hw_pos (j₀.succAbove k)
      have hw'_sum : ∑ k : Fin m, w' k = 3 := by
        dsimp only [w']
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k₀]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hsplit := Fin.sum_univ_succAbove w j₀
        linarith
      have hw'_mat : ∑ k : Fin m, w' k • rankOne (u' k) = matOne := by
        dsimp only [w', u']
        simp_rw [add_smul, Finset.sum_add_distrib]
        have hite : (∑ k : Fin m, (if k = k₀ then w j₀ else 0) • rankOne (u (j₀.succAbove k))) =
            w j₀ • rankOne (u j₀) := by
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀, hrank_eq]
          · intro k _ hk; simp [hk]
          · intro hk; exact (hk (Finset.mem_univ k₀)).elim
        rw [hite]
        calc (∑ k : Fin m, w (j₀.succAbove k) • rankOne (u (j₀.succAbove k))) +
              w j₀ • rankOne (u j₀)
            = w j₀ • rankOne (u j₀) +
                ∑ k : Fin m, w (j₀.succAbove k) • rankOne (u (j₀.succAbove k)) := add_comm _ _
          _ = ∑ i : Fin (m + 1), w i • rankOne (u i) :=
              (Fin.sum_univ_succAbove (fun i => w i • rankOne (u i)) j₀).symm
          _ = matOne := hw_mat
      obtain ⟨r, v, c, hr_le, hvC, hv_nc, hc_pos, hc_sum, hc_mat⟩ :=
        ih u' w' hu' hw'_pos hw'_sum hw'_mat
      exact ⟨r, v, c, hr_le.trans (Nat.le_succ m), hvC, hv_nc, hc_pos, hc_sum, hc_mat⟩
    · push Not at hpair
      exact ⟨m + 1, u, w, le_rfl, hu, hpair, hw_pos, hw_sum, hw_mat⟩

theorem appendix_a2_john_decomposition {Δ : Set R3}
    (hΔ : IsConvexBody Δ)
    (hΔ_symm : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ)
    (hJohn : IsInJohnPosition Δ) :
    ∃ (r : ℕ) (v : Fin r → R3) (c : Fin r → ℝ),
      3 ≤ r ∧ r ≤ 6 ∧
      (∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier Δ) ∧
      (∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t)) ∧
      (∀ s : Fin r, 0 < c s) ∧
      (∑ s : Fin r, c s = 3) ∧
      (∑ s : Fin r, c s • rankOne (v s) = matOne) ∧
      (∀ x : R3, x = ∑ s : Fin r, (c s * inner ℝ (v s) x) • v s) ∧
      (∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y) ∧
      (∀ s : Fin r, ∀ x ∈ Δ, |inner ℝ (v s) x| ≤ 1) := by
  let C : Set R3 := Metric.sphere (0 : R3) 1 ∩ frontier Δ
  have hC_unit : ∀ u ∈ C, ‖u‖ = 1 := fun u hu => mem_sphere_zero_iff_norm.mp hu.1
  have hmem_hull := one_third_symOne_mem_convexHull_contact hΔ hJohn
  have htr_one : ∀ X ∈ symRankOne '' C, symTraceLin X = 1 := by
    rintro _ ⟨u, huC, rfl⟩
    rw [symTrace_symRankOne, hC_unit u huC, one_pow]
  obtain ⟨r₀, z, α, hr₀_le, _, hz_mem, hα_pos, hα_sum, hz_comb⟩ :=
    caratheodory_sym3_trace_one htr_one hmem_hull
  have hex_u : ∀ i : Fin r₀, ∃ u ∈ C, symRankOne u = z i := fun i => hz_mem i
  choose u₀ hu₀_C hu₀_eq using hex_u
  let w₀ : Fin r₀ → ℝ := fun i => 3 * α i
  have hw₀_pos : ∀ i : Fin r₀, 0 < w₀ i := fun i => by dsimp only [w₀]; linarith [hα_pos i]
  have hw₀_sum : ∑ i : Fin r₀, w₀ i = 3 := by
    dsimp only [w₀]; rw [← Finset.mul_sum, hα_sum, mul_one]
  have hw₀_mat : ∑ i : Fin r₀, w₀ i • rankOne (u₀ i) = matOne := by
    have hsym_eq : ∑ i : Fin r₀, w₀ i • symRankOne (u₀ i) = symOne := by
      have h1 : ∑ i : Fin r₀, w₀ i • symRankOne (u₀ i) = (3 : ℝ) • ∑ i : Fin r₀, α i • z i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [w₀]
        rw [hu₀_eq i, mul_smul]
      rw [h1, hz_comb, smul_smul]; norm_num
    have hval := congrArg (Subtype.val : Sym3 → Mat3) hsym_eq
    simpa [symOne, symRankOne] using hval
  obtain ⟨r, v, c, hr_le_r₀, hv_C, hv_noncol, hc_pos, hc_sum, hc_mat⟩ :=
    merge_antipodal_contacts hC_unit r₀ u₀ w₀ hu₀_C hw₀_pos hw₀_sum hw₀_mat
  have hr_le6 : r ≤ 6 := hr_le_r₀.trans hr₀_le
  have hv_spec : ∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier Δ := fun s =>
    ⟨hC_unit _ (hv_C s), (hv_C s).2⟩
  have hvec_decomp : ∀ x : R3, x = ∑ s : Fin r, (c s * inner ℝ (v s) x) • v s := by
    intro x
    calc x = matApply matOne x := (matApply_matOne x).symm
      _ = matApply (∑ s : Fin r, c s • rankOne (v s)) x := by rw [hc_mat]
      _ = ∑ s : Fin r, matApply (c s • rankOne (v s)) x := matApply_sum _ _ x
      _ = ∑ s : Fin r, (c s * inner ℝ (v s) x) • v s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [matApply_smul, matApply_rankOne, smul_smul]
  have hinner_decomp : ∀ x y : R3,
      inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
    intro x y
    conv_lhs => rw [hvec_decomp x]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, mul_assoc]
  have hr_ge3 : 3 ≤ r := by
    let L : (Fin r → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun y => ∑ s : Fin r, y s • v s
        map_add' := fun y₁ y₂ => by
          simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a y => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have hsurj : Function.Surjective L := fun x =>
      ⟨fun s => c s * inner ℝ (v s) x, (hvec_decomp x).symm⟩
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rwa [finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hle
  have hsupport : ∀ s : Fin r, ∀ x ∈ Δ, |inner ℝ (v s) x| ≤ 1 := fun s =>
    contact_abs_inner_le_one hΔ hΔ_symm hJohn.1 (hv_spec s).1 (hv_spec s).2
  exact ⟨r, v, c, hr_ge3, hr_le6, hv_spec, hv_noncol, hc_pos, hc_sum, hc_mat,
    hvec_decomp, hinner_decomp, hsupport⟩

end

end Hadwiger3D

end

/- AppendixA3 MeanWidth -/
section

open Set Metric Finset MeasureTheory
open scoped Topology

namespace Hadwiger3D

noncomputable section

def orthoEquivOfRows (w : Fin 3 → R3) (hw : Orthonormal ℝ w) : R3 ≃ₗᵢ[ℝ] R3 :=
  (linearIsometryEquivOfOrthonormal hw).symm

@[simp] lemma orthoEquivOfRows_apply_coord (w : Fin 3 → R3) (hw : Orthonormal ℝ w)
    (y : R3) (i : Fin 3) :
    (orthoEquivOfRows w hw y) i = inner ℝ (w i) y := by
  unfold orthoEquivOfRows
  rw [← inner_stdBasisVec i ((linearIsometryEquivOfOrthonormal hw).symm y),
    ← (linearIsometryEquivOfOrthonormal hw).inner_map_map,
    linearIsometryEquivOfOrthonormal_apply hw i,
    LinearIsometryEquiv.apply_symm_apply]

lemma supportFn_ortho_unitCube (Q : R3 ≃ₗᵢ[ℝ] R3) (u : R3) :
    supportFn (Q.symm '' unitCube) u = ∑ i : Fin 3, |(Q u) i| := by
  have hcomp : IsCompact (Q.symm '' unitCube) := isCompact_unitCube.image Q.symm.continuous
  have hne : (Q.symm '' unitCube).Nonempty := ⟨Q.symm 0, ⟨0, fun i => by simp, rfl⟩⟩
  apply le_antisymm
  · rw [supportFn_le_iff hcomp hne]
    rintro _ ⟨x, hx, rfl⟩
    have hadj : inner ℝ (Q.symm x) u = inner ℝ x (Q u) := by
      rw [← Q.inner_map_map (Q.symm x) u, Q.apply_symm_apply]
    rw [hadj, PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    change (Q u) i * x i ≤ |(Q u) i|
    calc (Q u) i * x i ≤ |(Q u) i * x i| := le_abs_self _
      _ = |(Q u) i| * |x i| := abs_mul _ _
      _ ≤ |(Q u) i| * 1 := by gcongr; exact hx i
      _ = |(Q u) i| := mul_one _
  · let x₀ : R3 := WithLp.toLp 2 (fun i : Fin 3 => if 0 ≤ (Q u) i then (1 : ℝ) else -1)
    have hx₀ : x₀ ∈ unitCube := fun i => by
      change |if 0 ≤ (Q u) i then (1 : ℝ) else -1| ≤ 1
      split_ifs <;> norm_num
    have hval : inner ℝ (Q.symm x₀) u = ∑ i : Fin 3, |(Q u) i| := by
      rw [← Q.inner_map_map (Q.symm x₀) u, Q.apply_symm_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (Q u) i * (if 0 ≤ (Q u) i then (1 : ℝ) else -1) = |(Q u) i|
      split_ifs with hge
      · rw [mul_one, abs_of_nonneg hge]
      · push Not at hge
        rw [mul_neg_one, abs_of_neg hge]
    rw [← hval]
    exact inner_le_supportFn hcomp ⟨x₀, hx₀, rfl⟩ u

theorem meanWidth_ortho_unitCube (Q : R3 ≃ₗᵢ[ℝ] R3) :
    meanWidth (Q.symm '' unitCube) = 3 := by
  have instS2 : CompactSpace S2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hcomp : IsCompact (Q.symm '' unitCube) := isCompact_unitCube.image Q.symm.continuous
  have hne : (Q.symm '' unitCube).Nonempty := ⟨Q.symm 0, ⟨0, fun i => by simp, rfl⟩⟩
  rw [meanWidth_eq_two_expect_supportFn hcomp hne]
  have hsupp : ∀ u : S2,
      supportFn (Q.symm '' unitCube) u.1 = ∑ i : Fin 3, |(sphereMap Q u).1 i| :=
    fun u => supportFn_ortho_unitCube Q u.1
  simp_rw [hsupp]
  rw [integral_comp_sphereMap Q (fun u : S2 => ∑ i : Fin 3, |u.1 i|)]
  have hint : ∀ i : Fin 3, Integrable (fun u : S2 => |u.1 i|) σSphere := fun i =>
    (continuous_abs.comp ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ => hint i]
  have hcoord_int : ∀ i : Fin 3, ∫ u : S2, |u.1 i| ∂σSphere = 1 / 2 := by
    intro i
    let ei : R3 := stdBasisVec i
    have hei : ‖ei‖ = 1 := norm_stdBasisVec i
    have heq : (fun u : S2 => |u.1 i|) = fun u : S2 => |inner ℝ ei u.1| := by
      funext u
      rw [inner_stdBasisVec]
    rw [heq, integral_abs_inner_σSphere hei]
  simp_rw [hcoord_int]
  norm_num

theorem eq_zero_on_S2_of_nonneg_integral_eq_zero {g : S2 → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ u : S2, 0 ≤ g u)
    (hg_int_zero : ∫ u : S2, g u ∂σSphere = 0) :
    ∀ u : S2, g u = 0 := by
  have instS2 : CompactSpace S2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hg_int : Integrable g σSphere :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro u₀
  by_contra hne0
  have hpos : 0 < g u₀ := lt_of_le_of_ne (hg_nonneg u₀) (Ne.symm hne0)
  let η₀ : ℝ := g u₀ / 2
  have hη₀_pos : 0 < η₀ := half_pos hpos
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuous_iff.mp hg_cont u₀ η₀ hη₀_pos
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
  have hδ_lt2 : δ < 2 := (min_le_right _ _).trans_lt one_lt_two
  let Cap : Set S2 := {u : S2 | dist u.1 u₀.1 ≤ δ}
  have hCap_meas : MeasurableSet Cap :=
    (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const).measurableSet
  have hg_ge_on_Cap : ∀ u ∈ Cap, η₀ ≤ g u := by
    intro u hu
    have hdist_lt : dist u u₀ < δ₀ := by
      have h1 : dist u u₀ = dist u.1 u₀.1 := rfl
      rw [h1]
      exact lt_of_le_of_lt hu (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
    have hlt := hδ₀_ball u hdist_lt
    rw [Real.dist_eq, abs_lt] at hlt
    dsimp only [η₀] at hlt ⊢
    linarith
  have hind_le : ∀ u : S2, Cap.indicator (fun _ : S2 => η₀) u ≤ g u := by
    intro u
    by_cases hu : u ∈ Cap
    · rw [Set.indicator_of_mem hu]; exact hg_ge_on_Cap u hu
    · rw [Set.indicator_of_notMem hu]; exact hg_nonneg u
  have hind_int : Integrable (Cap.indicator (fun _ : S2 => η₀)) σSphere :=
    (integrable_const η₀).indicator hCap_meas
  have hint_ind : ∫ u : S2, Cap.indicator (fun _ : S2 => η₀) u ∂σSphere = η₀ * (δ ^ 2 / 4) := by
    obtain ⟨hcap_eq, _⟩ := σSphere_cap_pos u₀ hδ_pos hδ_lt2.le
    rw [integral_indicator hCap_meas, setIntegral_const, smul_eq_mul,
      Measure.real, hcap_eq, ENNReal.toReal_ofReal (by positivity : 0 ≤ δ ^ 2 / 4), mul_comm]
  have hle_int : η₀ * (δ ^ 2 / 4) ≤ ∫ u : S2, g u ∂σSphere := by
    rw [← hint_ind]
    exact integral_mono hind_int hg_int hind_le
  have hprod_pos : 0 < η₀ * (δ ^ 2 / 4) := mul_pos hη₀_pos (by positivity)
  linarith

private def cleToMat3 (L : R3 →L[ℝ] R3) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => (L (stdBasisVec p.2)) p.1)

private lemma matApply_cleToMat3 (L : R3 →L[ℝ] R3) (x : R3) :
    matApply (cleToMat3 L) x = L x := by
  have hx_sum : x = x 0 • stdBasisVec 0 + x 1 • stdBasisVec 1 + x 2 • stdBasisVec 2 := by
    ext j
    fin_cases j <;> simp [stdBasisVec]
  conv_rhs => rw [hx_sum]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  ext i
  rw [matApply_apply_coord, Fin.sum_univ_three]
  simp only [cleToMat3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change (L (stdBasisVec 0)) i * x 0 + (L (stdBasisVec 1)) i * x 1 +
      (L (stdBasisVec 2)) i * x 2 =
    x 0 * (L (stdBasisVec 0)) i + x 1 * (L (stdBasisVec 1)) i + x 2 * (L (stdBasisVec 2)) i
  ring

private lemma toMat_cleToMat3_mul_symm (M : R3 ≃L[ℝ] R3) :
    toMat (cleToMat3 M.toContinuousLinearMap) *
      toMat (cleToMat3 M.symm.toContinuousLinearMap) = 1 := by
  ext i j
  have hvec : matApply (ofMat (toMat (cleToMat3 M.toContinuousLinearMap) *
      toMat (cleToMat3 M.symm.toContinuousLinearMap))) (stdBasisVec j) = stdBasisVec j := by
    rw [matApply_mul, matApply_cleToMat3, matApply_cleToMat3]
    exact M.apply_symm_apply (stdBasisVec j)
  have h := congrArg (fun v : R3 => v i) hvec
  rw [matApply_apply_coord, Fin.sum_univ_three] at h
  fin_cases i <;> fin_cases j <;>
    simpa [ofMat, stdBasisVec] using h

theorem appendix_a3_meanWidth_le_three_and_eq_orthoCube {Δ : Set R3}
    (hΔ : IsConvexBody Δ)
    (hΔ_symm : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ)
    (hJohn : IsInJohnPosition Δ) :
    meanWidth Δ ≤ 3 ∧
    (meanWidth Δ = 3 → ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Δ = Q.symm '' unitCube) := by
  have instS2 : CompactSpace S2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  obtain ⟨r, v, c, hr_ge3, _, hv_spec, hv_noncol, hc_pos, hc_sum, _, _, hinner_decomp, hsupport⟩ :=
    appendix_a2_john_decomposition hΔ hΔ_symm hJohn
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  have hsupp_le_F : ∀ u : R3, supportFn Δ u ≤ F u := by
    intro u
    rw [supportFn_le_iff hΔ.isCompact hΔ.nonempty]
    intro x hx
    rw [hinner_decomp x u]
    refine Finset.sum_le_sum fun s _ => ?_
    have hcs := le_abs_self (inner ℝ (v s) x * inner ℝ (v s) u)
    rw [abs_mul] at hcs
    calc c s * inner ℝ (v s) x * inner ℝ (v s) u
        = c s * (inner ℝ (v s) x * inner ℝ (v s) u) := by ring
      _ ≤ c s * (|inner ℝ (v s) x| * |inner ℝ (v s) u|) :=
          mul_le_mul_of_nonneg_left hcs (hc_pos s).le
      _ ≤ c s * (1 * |inner ℝ (v s) u|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hsupport s x hx) (abs_nonneg _)) (hc_pos s).le
      _ = c s * |inner ℝ (v s) u| := by ring
  have hcont_h : Continuous (fun u : S2 => supportFn Δ u.1) :=
    (supportFn_continuous hΔ.isCompact hΔ.nonempty).comp continuous_subtype_val
  have hcont_F : Continuous (fun u : S2 => F u.1) :=
    continuous_finsetSum _ fun s _ =>
      continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))
  have hint_h : Integrable (fun u : S2 => supportFn Δ u.1) σSphere :=
    hcont_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ s : Fin r, Integrable (fun u : S2 => c s * |inner ℝ (v s) u.1|) σSphere :=
    fun s =>
      (continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ)
          continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_F : Integrable (fun u : S2 => F u.1) σSphere :=
    hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt_F : ∫ u : S2, F u.1 ∂σSphere = 3 / 2 := by
    dsimp only [F]
    rw [integral_finsetSum _ fun s _ => hint_term s]
    have hterm : ∀ s : Fin r, ∫ u : S2, c s * |inner ℝ (v s) u.1| ∂σSphere = c s * (1 / 2) := by
      intro s
      rw [integral_const_mul, integral_abs_inner_σSphere (hv_spec s).1]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]
    norm_num
  have hInt_le : ∫ u : S2, supportFn Δ u.1 ∂σSphere ≤ 3 / 2 :=
    (integral_mono hint_h hint_F fun u => hsupp_le_F u.1).trans_eq hInt_F
  have hmw_eq : meanWidth Δ = 2 * ∫ u : S2, supportFn Δ u.1 ∂σSphere :=
    meanWidth_eq_two_expect_supportFn hΔ.isCompact hΔ.nonempty
  have hmw_le3 : meanWidth Δ ≤ 3 := by linarith
  refine ⟨hmw_le3, fun hmw_eq3 => ?_⟩
  have hInt_h_eq : ∫ u : S2, supportFn Δ u.1 ∂σSphere = 3 / 2 := by linarith
  let g : S2 → ℝ := fun u => F u.1 - supportFn Δ u.1
  have hg_zero : ∀ u : S2, g u = 0 :=
    eq_zero_on_S2_of_nonneg_integral_eq_zero (hcont_F.sub hcont_h)
      (fun u => sub_nonneg.mpr (hsupp_le_F u.1))
      (by dsimp only [g]; rw [integral_sub hint_F hint_h, hInt_F, hInt_h_eq, sub_self])
  have hEq_S2 : ∀ u : S2, supportFn Δ u.1 = F u.1 := fun u => by
    have := hg_zero u; dsimp only [g] at this; linarith
  have hEq_R3 : ∀ u : R3, supportFn Δ u = F u := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0; rw [supportFn_zero hΔ.nonempty]; simp [F]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let u0 : S2 := ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      have hu_eq : u = ‖u‖ • u0.1 := by simp [u0, smul_smul, mul_inv_cancel₀ hpos.ne']
      rw [hu_eq, supportFn_smul_nonneg hΔ.isCompact hΔ.nonempty hpos.le, hEq_S2 u0]
      dsimp only [F]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [inner_smul_right, abs_mul, abs_of_pos hpos]
      ring
  have hv_ortho : Orthonormal ℝ v := by
    refine ⟨fun t => (hv_spec t).1, fun {t s} hts => ?_⟩
    have hvt_supp : supportFn Δ (v t) = 1 := by
      apply le_antisymm
      · rw [supportFn_le_iff hΔ.isCompact hΔ.nonempty]
        intro x hx; rw [real_inner_comm]; exact (le_abs_self _).trans (hsupport t x hx)
      · have hvt_mem : v t ∈ Δ :=
          hJohn.1 (by rw [unitBall, Metric.mem_closedBall, dist_zero_right, (hv_spec t).1])
        calc (1 : ℝ) = inner ℝ (v t) (v t) := by
                rw [real_inner_self_eq_norm_sq, (hv_spec t).1, one_pow]
          _ ≤ supportFn Δ (v t) := inner_le_supportFn hΔ.isCompact hvt_mem (v t)
    have hF_vt : F (v t) = 1 := (hEq_R3 (v t)).symm.trans hvt_supp
    have hsq_vt : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 = 1 := by
      have h1 := hinner_decomp (v t) (v t)
      rw [real_inner_self_eq_norm_sq, (hv_spec t).1, one_pow] at h1
      calc ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2
          = ∑ i : Fin r, c i * inner ℝ (v i) (v t) * inner ℝ (v i) (v t) :=
              Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
        _ = 1 := h1.symm
    have hsum_zero : ∑ i : Fin r,
      c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) = 0 := by
      have hsub : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) =
          F (v t) - ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 := by
        dsimp only [F]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hF_vt, hsq_vt, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
      intro i _
      have habs_le : |inner ℝ (v i) (v t)| ≤ 1 := by
        calc |inner ℝ (v i) (v t)| ≤ ‖v i‖ * ‖v t‖ := abs_real_inner_le_norm (v i) (v t)
          _ = 1 := by rw [(hv_spec i).1, (hv_spec t).1, mul_one]
      exact mul_nonneg (mul_nonneg (hc_pos i).le (abs_nonneg _)) (sub_nonneg.mpr habs_le)
    have hterm_s : c s * |inner ℝ (v s) (v t)| * (1 - |inner ℝ (v s) (v t)|) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero s (Finset.mem_univ s)
    have hne1 : 1 - |inner ℝ (v s) (v t)| ≠ 0 := by
      intro h0
      have habs1 : |inner ℝ (v s) (v t)| = 1 := by linarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with hp | hm
      · have hsq : ‖v s - v t‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, (hv_spec s).1, (hv_spec t).1, hp]; ring
        exact (hv_noncol s t hts.symm).1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
      · have hsq : ‖v s + v t‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, (hv_spec s).1, (hv_spec t).1, hm]; ring
        exact (hv_noncol s t hts.symm).2
          (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    have habs0 : |inner ℝ (v s) (v t)| = 0 := by
      rcases mul_eq_zero.mp hterm_s with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact absurd h1a (hc_pos s).ne'
        · exact h1b
      · exact absurd h2 hne1
    dsimp only
    rw [real_inner_comm]
    exact abs_eq_zero.mp habs0
  have hr_le3 : r ≤ 3 := by
    have hcard := hv_ortho.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  have hr_eq : r = 3 := le_antisymm hr_le3 hr_ge3
  have hc_one : ∀ t : Fin r, c t = 1 := by
    intro t
    have h1 := hinner_decomp (v t) (v t)
    rw [real_inner_self_eq_norm_sq, (hv_spec t).1, one_pow, Finset.sum_eq_single t] at h1
    · rw [real_inner_self_eq_norm_sq, (hv_spec t).1, one_pow, mul_one, mul_one] at h1
      exact h1.symm
    · intro s _ hst; simp [hv_ortho.2 hst]
    · intro ht; exact (ht (Finset.mem_univ t)).elim
  let e : Fin 3 ≃ Fin r := finCongr hr_eq.symm
  let w : Fin 3 → R3 := fun i => v (e i)
  have hw_ortho : Orthonormal ℝ w := hv_ortho.comp e e.injective
  let Q : R3 ≃ₗᵢ[ℝ] R3 := orthoEquivOfRows w hw_ortho
  have hSupp_eq : ∀ u : R3, supportFn Δ u = supportFn (Q.symm '' unitCube) u := by
    intro u
    rw [hEq_R3 u, supportFn_ortho_unitCube Q u]
    dsimp only [F]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Q, w, hc_one (e i)]
  have hcompQ : IsCompact (Q.symm '' unitCube) := isCompact_unitCube.image Q.symm.continuous
  have hneQ : (Q.symm '' unitCube).Nonempty := ⟨Q.symm 0, ⟨0, fun i => by simp, rfl⟩⟩
  have hconvQ : Convex ℝ (Q.symm '' unitCube) := convex_unitCube.linear_image Q.symm.toLinearMap
  exact ⟨Q, eq_of_supportFn_eq hΔ.isCompact hΔ.nonempty hΔ.convex hcompQ hneQ hconvQ hSupp_eq⟩

theorem appendix_a3_converse_john_affineCube {Δ : Set R3}
    (hJohn : IsInJohnPosition Δ) (M : R3 ≃L[ℝ] R3) (hΔ_eq : Δ = M '' unitCube) :
    (∃ Q : R3 ≃ₗᵢ[ℝ] R3, Δ = Q.symm '' unitCube) ∧ meanWidth Δ = 3 := by
  let M_mat : Mat3 := cleToMat3 M.toContinuousLinearMap
  let T_mat : Mat3 := cleToMat3 M.symm.toContinuousLinearMap
  have hMB_sub : matApply M_mat '' unitBall ⊆ Δ := by
    rw [hΔ_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, closedBall_subset_unitCube hx, (matApply_cleToMat3 M.toContinuousLinearMap x).symm⟩
  have hdetM_le1 : |matDet M_mat| ≤ 1 := hJohn.2 M_mat hMB_sub
  have hdet_prod : matDet M_mat * matDet T_mat = 1 := by
    unfold matDet
    rw [← Matrix.det_mul, toMat_cleToMat3_mul_symm M, Matrix.det_one]
  have hdetT_abs_ge1 : 1 ≤ |matDet T_mat| := by
    have hprod_abs : |matDet M_mat| * |matDet T_mat| = 1 := by
      rw [← abs_mul, hdet_prod, abs_one]
    nlinarith [abs_nonneg (matDet T_mat)]
  let T : Matrix (Fin 3) (Fin 3) ℝ := toMat T_mat
  have hdetT_sq_ge1 : 1 ≤ T.det ^ 2 := by
    have h1 : 1 ≤ |T.det| := hdetT_abs_ge1
    nlinarith [h1, sq_abs T.det]
  let r : Fin 3 → R3 := fun i => rowVec T i
  have hTB_cube : ∀ u ∈ unitBall, ∀ i : Fin 3, |inner ℝ (r i) u| ≤ 1 := by
    intro u hu i
    have hTu_mem : M.symm u ∈ unitCube := by
      have huΔ : u ∈ Δ := hJohn.1 hu
      rw [hΔ_eq] at huΔ
      rcases huΔ with ⟨x, hx, rfl⟩
      rwa [M.symm_apply_apply]
    have hbound_i : |(M.symm u) i| ≤ 1 := hTu_mem i
    have hcoord : (M.symm u) i = inner ℝ (r i) u :=
      (congrArg (fun v : R3 => v i) (matApply_cleToMat3 M.symm.toContinuousLinearMap u).symm).trans
        (matApply_coord_eq_inner_rowVec T_mat u i)
    rwa [hcoord] at hbound_i
  have hr_norm_le1 : ∀ i : Fin 3, ‖r i‖ ≤ 1 := by
    intro i
    by_cases hri0 : r i = 0
    · rw [hri0, norm_zero]; exact zero_le_one
    · have hpos : 0 < ‖r i‖ := norm_pos_iff.mpr hri0
      let u : R3 := ‖r i‖⁻¹ • r i
      have hu_ball : u ∈ unitBall := by
        rw [unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hbound := hTB_cube u hu_ball i
      dsimp only [u] at hbound
      rw [inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖r i‖⁻¹ * ‖r i‖ ^ 2 = ‖r i‖ by field_simp,
        abs_of_pos hpos] at hbound
      exact hbound
  have hr_sq_le1 : ∀ i : Fin 3, ‖r i‖ ^ 2 ≤ 1 := fun i => by
    nlinarith [norm_nonneg (r i), hr_norm_le1 i]
  have hlagrange_step : ∀ (i j k : Fin 3),
      T.det = inner ℝ (r i) (cross3 (r j) (r k)) →
      ‖r i‖ = 1 ∧ inner ℝ (r j) (r k) = 0 := by
    intro i j k hdet_eq
    have hcs_sq : (inner ℝ (r i) (cross3 (r j) (r k))) ^ 2 ≤
        ‖r i‖ ^ 2 * ‖cross3 (r j) (r k)‖ ^ 2 := by
      have hcs := abs_real_inner_le_norm (r i) (cross3 (r j) (r k))
      nlinarith [hcs, abs_nonneg (inner ℝ (r i) (cross3 (r j) (r k))),
        sq_abs (inner ℝ (r i) (cross3 (r j) (r k)))]
    have hchain1 : 1 ≤ ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2 - (inner ℝ (r j) (r k)) ^ 2) := by
      calc (1 : ℝ) ≤ T.det ^ 2 := hdetT_sq_ge1
        _ = (inner ℝ (r i) (cross3 (r j) (r k))) ^ 2 := by rw [hdet_eq]
        _ ≤ ‖r i‖ ^ 2 * ‖cross3 (r j) (r k)‖ ^ 2 := hcs_sq
        _ = ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2 - (inner ℝ (r j) (r k)) ^ 2) := by
            rw [norm_cross3_sq]
    have hri_sq : 0 ≤ ‖r i‖ ^ 2 := sq_nonneg _
    have hrj_sq : 0 ≤ ‖r j‖ ^ 2 := sq_nonneg _
    have hrk_sq : 0 ≤ ‖r k‖ ^ 2 := sq_nonneg _
    have hjk_le1 : ‖r j‖ ^ 2 * ‖r k‖ ^ 2 ≤ 1 := by
      nlinarith [hr_sq_le1 j, hr_sq_le1 k]
    have hchain2 : ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2 - (inner ℝ (r j) (r k)) ^ 2) ≤
        ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (inner ℝ (r j) (r k))]) hri_sq
    have hchain3 : ‖r i‖ ^ 2 * (‖r j‖ ^ 2 * ‖r k‖ ^ 2) ≤ 1 := by
      nlinarith [hr_sq_le1 i, hjk_le1]
    have hri_sq_eq1 : ‖r i‖ ^ 2 = 1 := by nlinarith [hr_sq_le1 i]
    have hri_eq1 : ‖r i‖ = 1 := by nlinarith [norm_nonneg (r i)]
    have hjk_orth_sq : (inner ℝ (r j) (r k)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (inner ℝ (r j) (r k))]
    exact ⟨hri_eq1, sq_eq_zero_iff.mp hjk_orth_sq⟩
  obtain ⟨hr0_norm, h12_orth⟩ := hlagrange_step 0 1 2 (det_eq_inner_row0_cross T)
  obtain ⟨hr1_norm, h20_orth⟩ := hlagrange_step 1 2 0 (det_eq_inner_row1_cross T)
  obtain ⟨hr2_norm, h01_orth⟩ := hlagrange_step 2 0 1 (det_eq_inner_row2_cross T)
  have hr_ortho : Orthonormal ℝ r := by
    refine ⟨fun i => ?_, fun {i j} hij => ?_⟩
    · fin_cases i
      · exact hr0_norm
      · exact hr1_norm
      · exact hr2_norm
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h01_orth
      · rw [real_inner_comm]; exact h20_orth
      · rw [real_inner_comm]; exact h01_orth
      · exact (hij rfl).elim
      · exact h12_orth
      · exact h20_orth
      · rw [real_inner_comm]; exact h12_orth
      · exact (hij rfl).elim
  let Q : R3 ≃ₗᵢ[ℝ] R3 := orthoEquivOfRows r hr_ortho
  have hQ_eq_Msymm : ∀ y : R3, Q y = M.symm y := by
    intro y
    ext i
    rw [orthoEquivOfRows_apply_coord, ← matApply_coord_eq_inner_rowVec, matApply_cleToMat3]
    rfl
  have hM_eq_Qsymm : ∀ x : R3, M x = Q.symm x := by
    intro x
    apply Q.injective
    rw [Q.apply_symm_apply, hQ_eq_Msymm, M.symm_apply_apply]
  have hΔ_ortho : Δ = Q.symm '' unitCube := by
    rw [hΔ_eq]
    ext y
    simp only [Set.mem_image, hM_eq_Qsymm]
  exact ⟨⟨Q, hΔ_ortho⟩, hΔ_ortho ▸ meanWidth_ortho_unitCube Q⟩

end

end Hadwiger3D

end

/- Section3 3 JohnMeanWidth -/
section

open Set Metric Finset MeasureTheory
open scoped Topology

namespace Hadwiger3D

noncomputable section

theorem isAffineCube_image_affine_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsAffineCube ((fun x => A x + b) '' K) ↔ IsAffineCube K := by
  constructor
  · rintro ⟨B, c, h⟩
    refine ⟨B.trans A.symm, A.symm (c - b), ?_⟩
    ext x
    constructor
    · intro hx
      have hAx : A x + b ∈ (fun y => B y + c) '' unitCube := by rw [← h]; exact ⟨x, hx, rfl⟩
      rcases hAx with ⟨u, hu, huEq⟩
      dsimp only at huEq
      refine ⟨u, hu, ?_⟩
      change A.symm (B u) + A.symm (c - b) = x
      rw [← map_add]
      have h1 : B u + (c - b) = A x := by
        calc B u + (c - b) = (B u + c) - b := by abel
          _ = (A x + b) - b := by rw [huEq]
          _ = A x := by abel
      rw [h1, A.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩
      have hmem : B u + c ∈ (fun y => A y + b) '' K := by rw [h]; exact ⟨u, hu, rfl⟩
      rcases hmem with ⟨y, hy, hyEq⟩
      dsimp only at hyEq
      have hxy : y = A.symm (B u) + A.symm (c - b) := by
        have h1 : A y = B u + (c - b) := by
          calc A y = (A y + b) - b := by abel
            _ = (B u + c) - b := by rw [hyEq]
            _ = B u + (c - b) := by abel
        calc y = A.symm (A y) := (A.symm_apply_apply y).symm
          _ = A.symm (B u + (c - b)) := by rw [h1]
          _ = A.symm (B u) + A.symm (c - b) := map_add _ _ _
      change A.symm (B u) + A.symm (c - b) ∈ K
      rwa [← hxy]
  · rintro ⟨B, c, rfl⟩
    refine ⟨B.trans A, A c + b, ?_⟩
    ext x
    simp only [Set.mem_image, ContinuousLinearEquiv.trans_apply]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by rw [map_add]; abel⟩,
      by rintro ⟨u, hu, rfl⟩; exact ⟨B u + c, ⟨u, hu, rfl⟩, by rw [map_add]; abel⟩⟩

theorem isAffineCube_image_linearEquiv_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) :
    IsAffineCube (A '' K) ↔ IsAffineCube K := by
  simpa using isAffineCube_image_affine_iff K A 0

theorem symm_affineCube_center_zero {Δ : Set R3}
    (hΔ_symm : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ) (hCube : IsAffineCube Δ) :
    ∃ M : R3 ≃L[ℝ] R3, Δ = M '' unitCube := by
  rcases hCube with ⟨A, c₀, hΔ⟩
  have hc₀ : c₀ = 0 := by
    let u : R3 := A.symm c₀
    let y : R3 := WithLp.toLp 2 (fun i : Fin 3 => if 0 ≤ u i then (1 : ℝ) else -1)
    have hy : y ∈ unitCube := fun i => by
      change |if 0 ≤ u i then (1 : ℝ) else -1| ≤ 1
      split_ifs <;> norm_num
    have hmem : A y + c₀ ∈ Δ := by rw [hΔ]; exact ⟨y, hy, rfl⟩
    have hneg : -(A y + c₀) ∈ Δ := (hΔ_symm _).mp hmem
    rw [hΔ] at hneg
    rcases hneg with ⟨y', hy', hy'Eq⟩
    have hy'_eq : y' = -y - (2 : ℝ) • u := by
      apply A.injective
      rw [map_sub, map_neg, map_smul, A.apply_symm_apply c₀]
      ext i
      have hi := congrArg (fun v : R3 => v i) hy'Eq
      change A y' i + c₀ i = -(A y i + c₀ i) at hi
      change A y' i = -A y i - 2 * c₀ i
      linarith
    have hu0 : u = 0 := by
      ext i
      change u i = 0
      have hi : |y' i| ≤ 1 := hy' i
      rw [hy'_eq] at hi
      change |-y i - 2 * u i| ≤ 1 at hi
      have hyi : y i = if 0 ≤ u i then (1 : ℝ) else -1 := rfl
      rw [hyi] at hi
      split_ifs at hi with hge <;> (rw [abs_le] at hi; linarith)
    calc c₀ = A u := (A.apply_symm_apply c₀).symm
      _ = A 0 := by rw [hu0]
      _ = 0 := map_zero A
  refine ⟨A, ?_⟩
  simpa [hc₀] using hΔ

private lemma unitCube_subset_of_corners_mem {K₀ : Set R3} (hconv : Convex ℝ K₀)
    (hcorners : ∀ ε : R3, (∀ i : Fin 3, ε i = 1 ∨ ε i = -1) → ε ∈ K₀) :
    unitCube ⊆ K₀ := by
  let mk : ℝ → ℝ → ℝ → R3 := fun a b c => WithLp.toLp 2 ![a, b, c]
  have hmk_signs : ∀ a b c : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      mk a b c ∈ K₀ := fun a b c ha hb hc =>
    hcorners _ fun i => by fin_cases i <;> assumption
  have hcombo : ∀ {u v : R3}, u ∈ K₀ → v ∈ K₀ → ∀ t : ℝ, |t| ≤ 1 →
      ((1 + t) / 2) • u + ((1 - t) / 2) • v ∈ K₀ := by
    intro u v hu hv t ht
    rw [abs_le] at ht
    exact hconv hu hv (by linarith) (by linarith) (by ring)
  have step1 : ∀ a b t : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → |t| ≤ 1 →
      mk a b t ∈ K₀ := by
    intro a b t ha hb ht
    convert hcombo (hmk_signs a b 1 ha hb (Or.inl rfl))
      (hmk_signs a b (-1) ha hb (Or.inr rfl)) t ht using 1
    ext i; fin_cases i <;> simp [mk] <;> ring
  have step2 : ∀ a t₁ t₂ : ℝ, (a = 1 ∨ a = -1) → |t₁| ≤ 1 → |t₂| ≤ 1 →
      mk a t₁ t₂ ∈ K₀ := by
    intro a t₁ t₂ ha ht₁ ht₂
    convert hcombo (step1 a 1 t₂ ha (Or.inl rfl) ht₂)
      (step1 a (-1) t₂ ha (Or.inr rfl) ht₂) t₁ ht₁ using 1
    ext i; fin_cases i <;> simp [mk] <;> ring
  intro x hx
  convert hcombo (step2 1 (x 1) (x 2) (Or.inl rfl) (hx 1) (hx 2))
    (step2 (-1) (x 1) (x 2) (Or.inr rfl) (hx 1) (hx 2)) (x 0) (hx 0) using 1
  ext i; fin_cases i <;> simp [mk] <;> ring

theorem lemma_diff_affineCube {K : Set R3} (hK : IsConvexBody K) :
    IsAffineCube (centralSymmetral K) ↔ IsAffineCube K := by
  constructor
  · intro hΔ_cube
    obtain ⟨A, hΔ_eq⟩ := symm_affineCube_center_zero (centralSymmetral_symm K) hΔ_cube
    let Khat : Set R3 := A.symm '' K
    have hKhat : IsConvexBody Khat := isConvexBody_image_linearEquiv hK A.symm
    have hKhat_sym : centralSymmetral Khat = unitCube := by
      rw [centralSymmetral_image_linearEquiv, hΔ_eq, ← Set.image_comp]
      have hcomp : (⇑A.symm ∘ ⇑A) = id := funext A.symm_apply_apply
      rw [hcomp, Set.image_id]
    have hex_min : ∀ j : Fin 3, ∃ p ∈ Khat, ∀ x ∈ Khat, p j ≤ x j := fun j =>
      hKhat.isCompact.exists_isMinOn hKhat.nonempty (EuclideanSpace.proj j).continuous.continuousOn
    choose p hp_mem hp_min using hex_min
    let t₀ : R3 := WithLp.toLp 2 (fun j : Fin 3 => p j j + 1)
    let K₀ : Set R3 := (fun x => x - t₀) '' Khat
    have hK₀_conv : Convex ℝ K₀ := by
      have h := (isConvexBody_image_affine hKhat (ContinuousLinearEquiv.refl ℝ R3) (-t₀)).convex
      simpa [K₀, sub_eq_add_neg] using h
    have hK₀_sym : centralSymmetral K₀ = unitCube := by
      rw [centralSymmetral_translate, hKhat_sym]
    have hK₀_sub : K₀ ⊆ unitCube := by
      rintro _ ⟨x, hx, rfl⟩ j
      have hlo : -1 ≤ x j - (p j j + 1) := by linarith [hp_min j x hx]
      have hdiff_mem : (1 / 2 : ℝ) • (x - p j) ∈ unitCube := by
        rw [← hKhat_sym]
        exact ⟨x, hx, p j, hp_mem j, rfl⟩
      have hj := hdiff_mem j
      change |(1 / 2 : ℝ) * (x j - p j j)| ≤ 1 at hj
      rw [abs_le] at hj
      have hhi : x j - (p j j + 1) ≤ 1 := by linarith
      change |x j - (p j j + 1)| ≤ 1
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hK₀_corners : ∀ ε : R3, (∀ i : Fin 3, ε i = 1 ∨ ε i = -1) → ε ∈ K₀ := by
      intro ε hε
      have hε_cube : ε ∈ unitCube := fun i => by rcases hε i with h | h <;> simp [h]
      rw [← hK₀_sym] at hε_cube
      rcases hε_cube with ⟨x, hx, y, hy, hxy⟩
      have hx_eq : x = ε := by
        ext i
        have hi := congrArg (fun v : R3 => v i) hxy
        change ε i = (1 / 2 : ℝ) * (x i - y i) at hi
        have hxi := abs_le.mp (hK₀_sub hx i)
        have hyi := abs_le.mp (hK₀_sub hy i)
        rcases hε i with h | h <;> linarith
      rwa [← hx_eq]
    have hK₀_eq : K₀ = unitCube :=
      Set.Subset.antisymm hK₀_sub (unitCube_subset_of_corners_mem hK₀_conv hK₀_corners)
    refine ⟨A, A t₀, ?_⟩
    ext x
    constructor
    · intro hx
      have hx' : A.symm x - t₀ ∈ unitCube := by
        rw [← hK₀_eq]
        exact ⟨A.symm x, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨A.symm x - t₀, hx', ?_⟩
      dsimp only
      rw [map_sub, A.apply_symm_apply]; abel
    · rintro ⟨u, hu, rfl⟩
      rw [← hK₀_eq] at hu
      rcases hu with ⟨_, ⟨z, hz, rfl⟩, hyu⟩
      have hzu : z = A u + A t₀ := by
        have h1 : A.symm z = u + t₀ := by
          have hyu' : A.symm z - t₀ = u := hyu
          calc A.symm z = (A.symm z - t₀) + t₀ := by abel
            _ = u + t₀ := by rw [hyu']
        calc z = A (A.symm z) := (A.apply_symm_apply z).symm
          _ = A (u + t₀) := by rw [h1]
          _ = A u + A t₀ := map_add _ _ _
      dsimp only
      rwa [← hzu]
  · rintro ⟨M, b, rfl⟩
    refine ⟨M, 0, ?_⟩
    rw [centralSymmetral_image_affine, centralSymmetral_unitCube]
    simp

def johnZonotope {r : ℕ} (v : Fin r → R3) (c : Fin r → ℝ) : Set R3 :=
  {z : R3 | ∃ t : Fin r → ℝ, (∀ s : Fin r, |t s| ≤ c s) ∧ z = ∑ s : Fin r, t s • v s}

theorem theorem_john_decomposition {Δ : Set R3}
    (hΔ : IsConvexBody Δ)
    (hΔ_symm : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ)
    (hJohn : IsInJohnPosition Δ) :
    ∃ (r : ℕ) (v : Fin r → R3) (c : Fin r → ℝ),
      3 ≤ r ∧ r ≤ 6 ∧
      (∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier Δ) ∧
      (∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t)) ∧
      (∀ s : Fin r, 0 < c s) ∧
      (∑ s : Fin r, c s = 3) ∧
      (∑ s : Fin r, c s • rankOne (v s) = matOne) ∧
      (∀ x : R3, x = ∑ s : Fin r, (c s * inner ℝ (v s) x) • v s) ∧
      (∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y) ∧
      (∀ s : Fin r, ∀ x ∈ Δ, |inner ℝ (v s) x| ≤ 1) ∧
      (Δ ⊆ johnZonotope v c) ∧
      (meanWidth (johnZonotope v c) = 3) := by
  have instS2 : CompactSpace S2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  obtain ⟨r, v, c, hr3, hr6, hv_spec, hv_nc, hc_pos, hc_sum, hc_mat, hvec, hinner, hsupp⟩ :=
    appendix_a2_john_decomposition hΔ hΔ_symm hJohn
  have hZ_sub : Δ ⊆ johnZonotope v c := by
    intro x hx
    refine ⟨fun s => c s * inner ℝ (v s) x, fun s => ?_, hvec x⟩
    rw [abs_mul, abs_of_pos (hc_pos s)]
    calc c s * |inner ℝ (v s) x| ≤ c s * 1 :=
          mul_le_mul_of_nonneg_left (hsupp s x hx) (hc_pos s).le
      _ = c s := mul_one _
  have hZ_comp : IsCompact (johnZonotope v c) := by
    let Box : Set (Fin r → ℝ) := Set.pi Set.univ fun s => Set.Icc (-(c s)) (c s)
    let Φ : (Fin r → ℝ) → R3 := fun t => ∑ s : Fin r, t s • v s
    have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
    have hΦ : Continuous Φ :=
      continuous_finsetSum _ fun s _ => (continuous_apply s).smul continuous_const
    have hEq : johnZonotope v c = Φ '' Box := by
      ext z
      simp only [johnZonotope, Box, Φ, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi,
        Set.mem_Icc, ← abs_le]
      exact ⟨fun ⟨t, ht, hz⟩ => ⟨t, ht, hz.symm⟩, fun ⟨t, ht, hz⟩ => ⟨t, ht, hz.symm⟩⟩
    rw [hEq]
    exact hBox.image hΦ
  have hZ_ne : (johnZonotope v c).Nonempty :=
    ⟨0, 0, fun s => by simp [(hc_pos s).le], by simp⟩
  have hZ_supp : ∀ u : R3, supportFn (johnZonotope v c) u =
      ∑ s : Fin r, c s * |inner ℝ (v s) u| := by
    intro u
    apply le_antisymm
    · rw [supportFn_le_iff hZ_comp hZ_ne]
      rintro _ ⟨t, ht, rfl⟩
      rw [sum_inner]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      calc t s * inner ℝ (v s) u ≤ |t s * inner ℝ (v s) u| := le_abs_self _
        _ = |t s| * |inner ℝ (v s) u| := abs_mul _ _
        _ ≤ c s * |inner ℝ (v s) u| := mul_le_mul_of_nonneg_right (ht s) (abs_nonneg _)
    · let t₀ : Fin r → ℝ := fun s => if 0 ≤ inner ℝ (v s) u then c s else -(c s)
      have ht₀ : ∀ s : Fin r, |t₀ s| ≤ c s := fun s => by
        dsimp only [t₀]
        split_ifs <;> simp [abs_of_pos (hc_pos s)]
      have hz₀ : ∑ s : Fin r, t₀ s • v s ∈ johnZonotope v c := ⟨t₀, ht₀, rfl⟩
      have hval : inner ℝ (∑ s : Fin r, t₀ s • v s) u =
          ∑ s : Fin r, c s * |inner ℝ (v s) u| := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [inner_smul_left, RCLike.conj_to_real]
        dsimp only [t₀]
        split_ifs with hge
        · rw [abs_of_nonneg hge]
        · push Not at hge
          rw [abs_of_neg hge]; ring
      rw [← hval]
      exact inner_le_supportFn hZ_comp hz₀ u
  have hZ_mw : meanWidth (johnZonotope v c) = 3 := by
    rw [meanWidth_eq_two_expect_supportFn hZ_comp hZ_ne]
    simp_rw [hZ_supp]
    have hint_term : ∀ s : Fin r, Integrable (fun u : S2 => c s * |inner ℝ (v s) u.1|) σSphere :=
      fun s =>
        (continuous_const.mul
          (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ)
            continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun s _ => hint_term s]
    have hterm : ∀ s : Fin r, ∫ u : S2, c s * |inner ℝ (v s) u.1| ∂σSphere = c s * (1 / 2) := by
      intro s
      rw [integral_const_mul, integral_abs_inner_σSphere (hv_spec s).1]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]
    norm_num
  exact ⟨r, v, c, hr3, hr6, hv_spec, hv_nc, hc_pos, hc_sum, hc_mat, hvec, hinner, hsupp,
    hZ_sub, hZ_mw⟩

theorem theorem_mean_width_john_rigidity {K : Set R3} (hK : IsConvexBody K)
    (hJohn : IsInJohnPosition (centralSymmetral K)) :
    let Δ := centralSymmetral K
    meanWidth Δ ≤ 3 ∧
    (meanWidth Δ = 3 ↔ ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Δ = Q.symm '' unitCube) ∧
    ((∃ Q : R3 ≃ₗᵢ[ℝ] R3, Δ = Q.symm '' unitCube) ↔ IsAffineCube K) ∧
    (¬ IsAffineCube K → meanWidth Δ < 3) := by
  dsimp only
  have hΔ : IsConvexBody (centralSymmetral K) := centralSymmetral_isConvexBody hK
  have hΔ_symm := centralSymmetral_symm K
  obtain ⟨hmw_le3, hmw_imp_ortho⟩ :=
    appendix_a3_meanWidth_le_three_and_eq_orthoCube hΔ hΔ_symm hJohn
  have hortho_iff_mw : (meanWidth (centralSymmetral K) = 3) ↔
      (∃ Q : R3 ≃ₗᵢ[ℝ] R3, centralSymmetral K = Q.symm '' unitCube) := by
    refine ⟨hmw_imp_ortho, ?_⟩
    rintro ⟨Q, hEq⟩
    rw [hEq]
    exact meanWidth_ortho_unitCube Q
  have hortho_iff_cube : (∃ Q : R3 ≃ₗᵢ[ℝ] R3, centralSymmetral K = Q.symm '' unitCube) ↔
      IsAffineCube K := by
    constructor
    · rintro ⟨Q, hEq⟩
      refine (lemma_diff_affineCube hK).mp ⟨Q.symm.toContinuousLinearEquiv, 0, ?_⟩
      simpa using hEq
    · intro hK_cube
      have hΔ_cube : IsAffineCube (centralSymmetral K) := (lemma_diff_affineCube hK).mpr hK_cube
      obtain ⟨M, hΔ_M⟩ := symm_affineCube_center_zero hΔ_symm hΔ_cube
      exact (appendix_a3_converse_john_affineCube hJohn M hΔ_M).1
  refine ⟨hmw_le3, hortho_iff_mw, hortho_iff_cube, fun hnot_cube => ?_⟩
  refine lt_of_le_of_ne hmw_le3 fun heq3 => hnot_cube ?_
  exact hortho_iff_cube.mp (hortho_iff_mw.mp heq3)

end

end Hadwiger3D

end

/- Background · SphericalDihedral -/
section

open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

private lemma dihedral_orthonormal_frame {n₁ n₂ : R3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hne : n₁ ≠ n₂) (hneg : n₁ ≠ -n₂) :
    let θ := Real.arccos (inner ℝ n₁ n₂)
    0 < θ ∧ θ < Real.pi ∧
      ∃ Q : R3 ≃ₗᵢ[ℝ] R3,
        Q (stdBasisVec 0) = n₁ ∧
        Q (Real.cos θ • stdBasisVec 0 + Real.sin θ • stdBasisVec 1) = n₂ ∧
        ∀ d : R3, inner ℝ n₁ d = 0 → inner ℝ n₂ d = 0 →
          d = inner ℝ (Q (stdBasisVec 2)) d • Q (stdBasisVec 2) := by
  have hlt1 : inner ℝ n₁ n₂ < 1 := by
    have hsub_ne : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < ‖n₁ - n₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)
    rw [norm_sub_sq_real, hn₁, hn₂] at hpos
    linarith
  have hgt_m1 : -1 < inner ℝ n₁ n₂ := by
    have hadd_ne : n₁ + n₂ ≠ 0 := fun h => hneg (eq_neg_of_add_eq_zero_left h)
    have hpos : 0 < ‖n₁ + n₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hadd_ne)
    rw [norm_add_sq_real, hn₁, hn₂] at hpos
    linarith
  set θ : ℝ := Real.arccos (inner ℝ n₁ n₂)
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hlt1
  have hθpi : θ < Real.pi :=
    lt_of_le_of_ne (Real.arccos_le_pi _) (mt Real.arccos_eq_pi.mp (not_le.mpr hgt_m1))
  have hcosθ : Real.cos θ = inner ℝ n₁ n₂ := Real.cos_arccos hgt_m1.le hlt1.le
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  let f₁ : R3 := n₁
  let f₂ : R3 := (Real.sin θ)⁻¹ • (n₂ - Real.cos θ • n₁)
  have hf₁ : ‖f₁‖ = 1 := hn₁
  have hf₁₂ : inner ℝ f₁ f₂ = 0 := by
    dsimp [f₁, f₂]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₁,
      one_pow, mul_one, hcosθ]
    ring
  have hf₂ : ‖f₂‖ = 1 := by
    dsimp [f₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsinθ_pos)]
    have hsq : ‖n₂ - Real.cos θ • n₁‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, hn₂, norm_smul, Real.norm_eq_abs, hn₁, mul_one, sq_abs,
        inner_smul_right, real_inner_comm n₁ n₂, ← hcosθ]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hnorm : ‖n₂ - Real.cos θ • n₁‖ = Real.sin θ := by
      nlinarith [norm_nonneg (n₂ - Real.cos θ • n₁), hsinθ_pos]
    rw [hnorm, inv_mul_cancel₀ hsinθ_pos.ne']
  let S : Submodule ℝ R3 := Submodule.span ℝ (Set.range ![f₁, f₂])
  have hdim_S : Module.finrank ℝ S ≤ 2 := by
    calc Module.finrank ℝ S
        ≤ Fintype.card (Fin 2) := finrank_span_le_card (Set.range ![f₁, f₂]) |>.trans (by
          rw [Set.toFinset_range]
          exact Finset.card_image_le)
      _ = 2 := by simp
  have hdim_orth : 1 ≤ Module.finrank ℝ Sᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : Sᗮ)
  have hv_ne' : (v : R3) ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
  let f₃ : R3 := ‖(v : R3)‖⁻¹ • (v : R3)
  have hf₃ : ‖f₃‖ = 1 := by
    dsimp [f₃]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne')),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne')]
  have hf₁₃ : inner ℝ f₁ f₃ = 0 := by
    dsimp [f₃]
    rw [inner_smul_right]
    have hv_orth : inner ℝ f₁ (v : R3) = 0 := by
      have hf₁_mem : f₁ ∈ S := Submodule.subset_span ⟨0, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hf₁_mem v.2
    rw [hv_orth, mul_zero]
  have hf₂₃ : inner ℝ f₂ f₃ = 0 := by
    dsimp [f₃]
    rw [inner_smul_right]
    have hv_orth : inner ℝ f₂ (v : R3) = 0 := by
      have hf₂_mem : f₂ ∈ S := Submodule.subset_span ⟨1, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hf₂_mem v.2
    rw [hv_orth, mul_zero]
  have horth : Orthonormal ℝ ![f₁, f₂, f₃] := by
    have hf₂₁ : inner ℝ f₂ f₁ = 0 := by rw [real_inner_comm, hf₁₂]
    have hf₃₁ : inner ℝ f₃ f₁ = 0 := by rw [real_inner_comm, hf₁₃]
    have hf₃₂ : inner ℝ f₃ f₂ = 0 := by rw [real_inner_comm, hf₂₃]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using hf₁
      · simpa using hf₂
      · simpa using hf₃
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  let Q : R3 ≃ₗᵢ[ℝ] R3 := linearIsometryEquivOfOrthonormal horth
  have hQ0 : Q (stdBasisVec 0) = f₁ := by
    simpa using linearIsometryEquivOfOrthonormal_apply horth 0
  have hQ1 : Q (stdBasisVec 1) = f₂ := by
    simpa using linearIsometryEquivOfOrthonormal_apply horth 1
  have hQ2 : Q (stdBasisVec 2) = f₃ := by
    simpa using linearIsometryEquivOfOrthonormal_apply horth 2
  refine ⟨hθ0, hθpi, Q, hQ0, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, hQ0, hQ1]
    dsimp [f₁, f₂]
    rw [smul_smul, mul_inv_cancel₀ hsinθ_pos.ne', one_smul]
    abel
  · intro d hd₁ hd₂
    have hdf₁ : inner ℝ f₁ d = 0 := hd₁
    have hdf₂ : inner ℝ f₂ d = 0 := by
      dsimp [f₂]
      rw [inner_smul_left, inner_sub_left, inner_smul_left, hd₁, hd₂]
      simp
    let b : OrthonormalBasis (Fin 3) ℝ R3 :=
      (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
        (by simp)).toOrthonormalBasis
        (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using horth)
    have hb0 : b 0 = f₁ := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb1 : b 1 = f₂ := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb2 : b 2 = f₃ := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hsum := b.sum_repr' d
    rw [Fin.sum_univ_three, hb0, hb1, hb2, hdf₁, hdf₂, zero_smul, zero_smul,
      zero_add, zero_add, ← hQ2] at hsum
    exact hsum.symm

private lemma integral_wedge_phi {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
      (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) = 2 * θ := by
  let g : ℝ → ℝ := fun ϕ => if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0
  have hg_meas : Measurable g := by
    have hS : MeasurableSet {ϕ : ℝ | Real.cos ϕ * Real.cos (ϕ - θ) < 0} :=
      (isOpen_lt (Real.continuous_cos.mul
        (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
        continuous_const).measurableSet
    exact measurable_const.piecewise hS measurable_const
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun ϕ => ?_))
    dsimp [g]
    split_ifs <;> norm_num
  have hg_pi : Function.Periodic g Real.pi := by
    intro ϕ
    dsimp [g]
    have h1 : Real.cos (ϕ + Real.pi) = -Real.cos ϕ := Real.cos_add_pi ϕ
    have h2 : Real.cos (ϕ + Real.pi - θ) = -Real.cos (ϕ - θ) := by
      have : ϕ + Real.pi - θ = (ϕ - θ) + Real.pi := by ring
      rw [this, Real.cos_add_pi]
    rw [h1, h2, neg_mul_neg]
  change ∫ ϕ in (0 : ℝ)..(2 * Real.pi), g ϕ = 2 * θ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 Real.pi)
    (hg_int Real.pi (2 * Real.pi))]
  have hsecond : ∫ ϕ in Real.pi..(2 * Real.pi), g ϕ = ∫ ϕ in (0 : ℝ)..Real.pi, g ϕ := by
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    simpa [h2pi, zero_add] using hg_pi.intervalIntegral_add_eq Real.pi 0
  have hshift : ∫ ϕ in (0 : ℝ)..Real.pi, g ϕ =
      ∫ ϕ in (-Real.pi / 2)..(Real.pi / 2), g ϕ := by
    have hhalf : -Real.pi / 2 + Real.pi = Real.pi / 2 := by ring
    simpa [hhalf, zero_add] using hg_pi.intervalIntegral_add_eq 0 (-Real.pi / 2)
  rw [hsecond, hshift]
  have hmain : ∫ ϕ in (-Real.pi / 2)..(Real.pi / 2), g ϕ = θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2),
      integral_Ioc_eq_integral_Ioo]
    have hcongr :
        ∫ ϕ in Set.Ioo (-Real.pi / 2) (Real.pi / 2), g ϕ =
        ∫ ϕ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          (Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2)).indicator (fun _ => (1 : ℝ)) ϕ := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun ϕ hϕ => ?_)
      have hcos_pos : 0 < Real.cos ϕ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hϕ.1], hϕ.2⟩
      have hiff : Real.cos ϕ * Real.cos (ϕ - θ) < 0 ↔ ϕ < θ - Real.pi / 2 := by
        rw [mul_neg_iff]
        constructor
        · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
          · by_contra hge
            push Not at hge
            have hnn : 0 ≤ Real.cos (ϕ - θ) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hϕ.2, hθ0]⟩
            linarith
          · linarith
        · intro hlt
          left
          refine ⟨hcos_pos, ?_⟩
          have hpos : 0 < Real.cos ((ϕ - θ) + Real.pi) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hϕ.1, hθpi], by linarith⟩
          rw [Real.cos_add_pi] at hpos
          linarith
      by_cases hlt : ϕ < θ - Real.pi / 2
      · have h1 : Real.cos ϕ * Real.cos (ϕ - θ) < 0 := hiff.mpr hlt
        have h2 : ϕ ∈ Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) := ⟨hϕ.1, hlt⟩
        simp [g, h1, h2]
      · have h1 : ¬ (Real.cos ϕ * Real.cos (ϕ - θ) < 0) := mt hiff.mp hlt
        have h2 : ϕ ∉ Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) := fun hm => hlt hm.2
        simp [g, h1, h2]
    rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter :
        Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2) =
          Set.Ioo (-Real.pi / 2) (θ - Real.pi / 2) :=
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right (by linarith))
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith

theorem σSphere_dihedral_wedge {n₁ n₂ : R3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hne : n₁ ≠ n₂) (hneg : n₁ ≠ -n₂) :
    σSphere {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0} =
      ENNReal.ofReal (Real.arccos (inner ℝ n₁ n₂) / Real.pi) := by
  obtain ⟨hθ0, hθpi, Q, hQ0, hQ12, _⟩ := dihedral_orthonormal_frame hn₁ hn₂ hne hneg
  set θ : ℝ := Real.arccos (inner ℝ n₁ n₂)
  let W : Set S2 := {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0}
  have hW_meas : MeasurableSet W := by
    have hcont : Continuous (fun w : S2 => inner ℝ n₁ w.1 * inner ℝ n₂ w.1) :=
      (continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)
    exact (isOpen_lt hcont continuous_const).measurableSet
  have htoReal : (σSphere W).toReal = θ / Real.pi := by
    have h1 : (σSphere W).toReal = ∫ w : S2, W.indicator (fun _ => (1 : ℝ)) w ∂σSphere := by
      rw [integral_indicator_const _ hW_meas, smul_eq_mul, mul_one, Measure.real]
    rw [h1, ← integral_comp_sphereMap Q]
    let g : S2 → ℝ := fun u => W.indicator (fun _ => (1 : ℝ)) (sphereMap Q u)
    have hg_int : Integrable g σSphere := by
      have hmeas : Measurable g :=
        (measurable_const.indicator hW_meas).comp (continuous_sphereMap Q).measurable
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun u => ?_))
      dsimp [g]
      by_cases hu : sphereMap Q u ∈ W
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    change ∫ u : S2, g u ∂σSphere = θ / Real.pi
    rw [integral_σSphere_eq_spherical hg_int]
    have hinner : ∀ ϕ : ℝ,
        ∫ ψ in (0 : ℝ)..Real.pi, g (sphericalPtS2 ψ ϕ) * Real.sin ψ =
        (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * 2 := by
      intro ϕ
      have hcongr :
          ∫ ψ in (0 : ℝ)..Real.pi, g (sphericalPtS2 ψ ϕ) * Real.sin ψ =
          ∫ ψ in (0 : ℝ)..Real.pi,
            (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * Real.sin ψ := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
        have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
        have hn1_in : inner ℝ n₁ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos ϕ := by
          rw [← hQ0, Q.inner_map_map, inner_stdBasisVec, sphericalPt_zero]
        have hn2_in : inner ℝ n₂ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos (ϕ - θ) := by
          rw [← hQ12, Q.inner_map_map, inner_add_left, inner_smul_left, inner_smul_left,
            conj_trivial, conj_trivial, inner_stdBasisVec, inner_stdBasisVec,
            sphericalPt_zero, sphericalPt_one, Real.cos_sub]
          ring
        have hprod :
            inner ℝ n₁ (Q (sphericalPt ψ ϕ)) * inner ℝ n₂ (Q (sphericalPt ψ ϕ)) =
              Real.sin ψ ^ 2 * (Real.cos ϕ * Real.cos (ϕ - θ)) := by
          rw [hn1_in, hn2_in]; ring
        have hiff :
            sphereMap Q (sphericalPtS2 ψ ϕ) ∈ W ↔ Real.cos ϕ * Real.cos (ϕ - θ) < 0 := by
          simp only [W, Set.mem_ofPred_eq, sphereMap_coe, sphericalPtS2_coe, hprod]
          exact mul_neg_iff.trans (by
            have hsq_pos : 0 < Real.sin ψ ^ 2 := sq_pos_of_pos hsin_pos
            constructor
            · rintro (⟨_, h⟩ | ⟨h, _⟩)
              · exact h
              · linarith
            · intro h
              exact Or.inl ⟨hsq_pos, h⟩)
        dsimp [g]
        by_cases hc : Real.cos ϕ * Real.cos (ϕ - θ) < 0
        · simp [Set.indicator_of_mem (hiff.mpr hc), hc]
        · simp [Set.indicator_of_notMem (mt hiff.mp hc), hc]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_mul_const, integral_wedge_phi hθ0 hθpi]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    norm_num
  rw [← ENNReal.ofReal_toReal (measure_ne_top σSphere W), htoReal]

private lemma integrable_proj_norm_dihedral_wedge (n₁ n₂ d : R3) (Q : R3 ≃ₗᵢ[ℝ] R3) :
    Integrable
      (fun u : S2 =>
        if inner ℝ n₁ (sphereMap Q u).1 * inner ℝ n₂ (sphereMap Q u).1 < 0 then
          ‖piW (sphereMap Q u).1 d‖
        else 0) σSphere := by
  have hnorm_piW_eq : ∀ w : S2, ‖piW w.1 d‖ = Real.sqrt (‖d‖ ^ 2 - (inner ℝ w.1 d) ^ 2) := by
    intro w
    have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp w.2) d
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hcont_norm : Continuous (fun w : S2 => ‖piW w.1 d‖) := by
    simp_rw [hnorm_piW_eq]
    exact Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_subtype_val.inner continuous_const).pow 2))
  have hW_meas : MeasurableSet {w : S2 | inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0} :=
    (isOpen_lt ((continuous_const.inner continuous_subtype_val).mul
      (continuous_const.inner continuous_subtype_val)) continuous_const).measurableSet
  let F : S2 → ℝ := fun w => if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0
  have hmeas : Measurable (fun u : S2 => F (sphereMap Q u)) :=
    (hcont_norm.measurable.piecewise hW_meas measurable_const).comp
      (continuous_sphereMap Q).measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable ‖d‖
    (Filter.Eventually.of_forall (fun u => ?_))
  change ‖if inner ℝ n₁ (sphereMap Q u).1 * inner ℝ n₂ (sphereMap Q u).1 < 0 then
      ‖piW (sphereMap Q u).1 d‖ else 0‖ ≤ ‖d‖
  by_cases hlt : inner ℝ n₁ (sphereMap Q u).1 * inner ℝ n₂ (sphereMap Q u).1 < 0
  · rw [ite_eq_left hlt, Real.norm_of_nonneg (norm_nonneg _)]
    have hsq := norm_piW_sq (mem_sphere_zero_iff_norm.mp (sphereMap Q u).2) d
    nlinarith [norm_nonneg (piW (sphereMap Q u).1 d), norm_nonneg d,
      sq_nonneg (inner ℝ (sphereMap Q u).1 d)]
  · rw [ite_eq_right hlt, norm_zero]
    exact norm_nonneg d

theorem integral_proj_norm_dihedral_wedge {n₁ n₂ d : R3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hne : n₁ ≠ n₂) (hneg : n₁ ≠ -n₂) (hd₁ : inner ℝ n₁ d = 0) (hd₂ : inner ℝ n₂ d = 0) :
    ∫ w : S2,
      (if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0) ∂σSphere =
      (Real.arccos (inner ℝ n₁ n₂) / Real.pi) * (∫ ξ : S2, ‖piW ξ.1 d‖ ∂σSphere) ∧
    (Real.arccos (inner ℝ n₁ n₂) / Real.pi) * (∫ ξ : S2, ‖piW ξ.1 d‖ ∂σSphere) =
      (1 / 4) * ‖d‖ * Real.arccos (inner ℝ n₁ n₂) := by
  have hfull := expect_norm_piXi_eq_pi_div_four d
  have hrhs : (Real.arccos (inner ℝ n₁ n₂) / Real.pi) * (∫ ξ : S2, ‖piW ξ.1 d‖ ∂σSphere) =
      (1 / 4) * ‖d‖ * Real.arccos (inner ℝ n₁ n₂) := by
    rw [hfull]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  refine ⟨?_, hrhs⟩
  rw [hrhs]
  obtain ⟨hθ0, hθpi, Q, hQ0, hQ12, hd_span⟩ := dihedral_orthonormal_frame hn₁ hn₂ hne hneg
  set θ : ℝ := Real.arccos (inner ℝ n₁ n₂)
  let f₃ : R3 := Q (stdBasisVec 2)
  have hf₃_norm : ‖f₃‖ = 1 := by simp [f₃, norm_stdBasisVec]
  have hd_eq : d = inner ℝ f₃ d • f₃ := hd_span d hd₁ hd₂
  have hd_norm : ‖d‖ = |inner ℝ f₃ d| := by
    conv_lhs => rw [hd_eq]
    rw [norm_smul, Real.norm_eq_abs, hf₃_norm, mul_one]
  let F : S2 → ℝ := fun w => if inner ℝ n₁ w.1 * inner ℝ n₂ w.1 < 0 then ‖piW w.1 d‖ else 0
  change ∫ w : S2, F w ∂σSphere = (1 / 4) * ‖d‖ * θ
  rw [← integral_comp_sphereMap Q]
  have hF_int : Integrable (fun u : S2 => F (sphereMap Q u)) σSphere :=
    integrable_proj_norm_dihedral_wedge n₁ n₂ d Q
  rw [integral_σSphere_eq_spherical hF_int]
  have hinner : ∀ ϕ : ℝ,
      ∫ ψ in (0 : ℝ)..Real.pi, F (sphereMap Q (sphericalPtS2 ψ ϕ)) * Real.sin ψ =
      (if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * (‖d‖ * (Real.pi / 2)) := by
    intro ϕ
    have hcongr :
        ∫ ψ in (0 : ℝ)..Real.pi, F (sphereMap Q (sphericalPtS2 ψ ϕ)) * Real.sin ψ =
        ∫ ψ in (0 : ℝ)..Real.pi,
          ((if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * ‖d‖) * Real.sin ψ ^ 2 := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
      have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
      have hn1_in : inner ℝ n₁ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos ϕ := by
        rw [← hQ0, Q.inner_map_map, inner_stdBasisVec, sphericalPt_zero]
      have hn2_in : inner ℝ n₂ (Q (sphericalPt ψ ϕ)) = Real.sin ψ * Real.cos (ϕ - θ) := by
        rw [← hQ12, Q.inner_map_map, inner_add_left, inner_smul_left, inner_smul_left,
          conj_trivial, conj_trivial, inner_stdBasisVec, inner_stdBasisVec,
          sphericalPt_zero, sphericalPt_one, Real.cos_sub]
        ring
      have hprod :
          inner ℝ n₁ (Q (sphericalPt ψ ϕ)) * inner ℝ n₂ (Q (sphericalPt ψ ϕ)) =
            Real.sin ψ ^ 2 * (Real.cos ϕ * Real.cos (ϕ - θ)) := by
        rw [hn1_in, hn2_in]; ring
      have hiff :
          inner ℝ n₁ (Q (sphericalPt ψ ϕ)) * inner ℝ n₂ (Q (sphericalPt ψ ϕ)) < 0 ↔
            Real.cos ϕ * Real.cos (ϕ - θ) < 0 := by
        rw [hprod, mul_neg_iff]
        have hsq_pos : 0 < Real.sin ψ ^ 2 := sq_pos_of_pos hsin_pos
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · linarith
        · intro h
          exact Or.inl ⟨hsq_pos, h⟩
      have hpiW_norm : ‖piW (Q (sphericalPt ψ ϕ)) d‖ = ‖d‖ * Real.sin ψ := by
        have hQnorm : ‖Q (sphericalPt ψ ϕ)‖ = 1 := by rw [Q.norm_map, norm_sphericalPt]
        have hsq := norm_piW_sq hQnorm d
        have hin : inner ℝ (Q (sphericalPt ψ ϕ)) d = inner ℝ f₃ d * Real.cos ψ := by
          conv_lhs => rw [hd_eq]
          rw [inner_smul_right]
          have h1 : inner ℝ (Q (sphericalPt ψ ϕ)) f₃ = Real.cos ψ := by
            dsimp [f₃]
            rw [Q.inner_map_map, inner_stdBasisVec_right, sphericalPt_two]
          rw [h1]
        rw [hin, hd_norm, sq_abs] at hsq
        have hsq2 : ‖piW (Q (sphericalPt ψ ϕ)) d‖ ^ 2 = (‖d‖ * Real.sin ψ) ^ 2 := by
          rw [hd_norm, mul_pow, sq_abs]
          nlinarith [Real.sin_sq_add_cos_sq ψ]
        have hnn1 : 0 ≤ ‖piW (Q (sphericalPt ψ ϕ)) d‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖d‖ * Real.sin ψ := mul_nonneg (norm_nonneg _) hsin_pos.le
        nlinarith
      change (if inner ℝ n₁ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 *
          inner ℝ n₂ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 < 0 then
          ‖piW (sphereMap Q (sphericalPtS2 ψ ϕ)).1 d‖ else 0) * Real.sin ψ =
        ((if Real.cos ϕ * Real.cos (ϕ - θ) < 0 then (1 : ℝ) else 0) * ‖d‖) * Real.sin ψ ^ 2
      have hiff' :
          inner ℝ n₁ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 *
            inner ℝ n₂ (sphereMap Q (sphericalPtS2 ψ ϕ)).1 < 0 ↔
          Real.cos ϕ * Real.cos (ϕ - θ) < 0 := hiff
      by_cases hc : Real.cos ϕ * Real.cos (ϕ - θ) < 0
      · rw [ite_eq_left (hiff'.mpr hc), ite_eq_left hc]
        change ‖piW (Q (sphericalPt ψ ϕ)) d‖ * Real.sin ψ = _
        rw [hpiW_norm]
        ring
      · rw [ite_eq_right (mt hiff'.mp hc), ite_eq_right hc]
        ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_wedge_phi hθ0 hθpi]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

end

end Hadwiger3D

end

/- Background · SphericalGreatCircle -/
section

open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

private def chosenPerpPair (w : S2) : Perp w.1 × Perp w.1 :=
  let h := exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma chosenPerpPair_spec (w : S2) :
    IsOrthonormalPair (chosenPerpPair w).1 (chosenPerpPair w).2 :=
  Classical.choose_spec
    (Classical.choose_spec (exists_orthonormalPair_in_perp (mem_sphere_zero_iff_norm.mp w.2)))

def greatCircleAvg (f : S2 → ℝ) (ξ : S2) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 (chosenPerpPair_spec ξ) α)

private lemma exists_cos_sin_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ α₀ : ℝ, Real.cos α₀ = a ∧ Real.sin α₀ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos]
    have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hb]
  · push Not at hb
    refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos ha1 ha2]
    · rw [Real.sin_neg, Real.sin_arccos]
      have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg hb, neg_neg]

private lemma perp_eq_inner_smul_add {w : S2} {e1 e2 : Perp w.1}
    (h : IsOrthonormalPair e1 e2) (v : Perp w.1) :
    v = inner ℝ e1 v • e1 + inner ℝ e2 v • e2 := by
  have hw0 : w.1 ≠ 0 := by
    intro h0
    have hnorm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hdim : Module.finrank ℝ (Perp w.1) = 2 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) +
        Module.finrank ℝ (Perp w.1) = Module.finrank ℝ R3 :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 :=
      finrank_span_singleton hw0
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  have horth : Orthonormal ℝ ![e1, e2] := by
    rcases h with ⟨h1, h2, h12⟩
    have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, h12]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using h1
      · simpa using h2
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  let b : OrthonormalBasis (Fin 2) ℝ (Perp w.1) :=
    (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
      (by simp [hdim])).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using horth)
  have hb0 : b 0 = e1 := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : b 1 = e2 := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hsum := b.sum_repr' v
  rw [Fin.sum_univ_two, hb0, hb1] at hsum
  exact hsum.symm

private lemma integral_uVecS2_eq_of_orthonormalPair (f : S2 → ℝ) {w : S2}
    {e1 e2 e1' e2' : Perp w.1} (h : IsOrthonormalPair e1 e2) (h' : IsOrthonormalPair e1' e2') :
    ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 h' α) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 h α) := by
  let a : ℝ := inner ℝ e1 e1'
  let b : ℝ := inner ℝ e2 e1'
  let c : ℝ := inner ℝ e1 e2'
  let d : ℝ := inner ℝ e2 e2'
  have he1' : e1' = a • e1 + b • e2 := perp_eq_inner_smul_add h e1'
  have he2' : e2' = c • e1 + d • e2 := perp_eq_inner_smul_add h e2'
  rcases h with ⟨h1, h2, h12⟩
  rcases h' with ⟨h1', h2', h12'⟩
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, h12]
  have h11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hnorm : inner ℝ e1' e1' = 1 := by rw [real_inner_self_eq_norm_sq, h1', one_pow]
    conv_lhs at hnorm => rw [he1']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h12, h21] at hnorm
    linarith
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have hnorm : inner ℝ e2' e2' = 1 := by rw [real_inner_self_eq_norm_sq, h2', one_pow]
    conv_lhs at hnorm => rw [he2']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h12, h21] at hnorm
    linarith
  have habcd : a * c + b * d = 0 := by
    have h0 : inner ℝ e1' e2' = 0 := h12'
    conv_lhs at h0 => rw [he1', he2']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h12, h21] at h0
    linarith
  obtain ⟨α₀, hcos0, hsin0⟩ := exists_cos_sin_of_sq_add_sq_eq_one hab
  have hdet_sq : (a * d - b * c) ^ 2 = 1 := by
    have hid : (a * d - b * c) ^ 2 =
        (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 := by ring
    rw [hid, hab, hcd, habcd]
    ring
  have hdet : a * d - b * c = 1 ∨ a * d - b * c = -1 := by
    have : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with hpos | hneg
    · left; linarith
    · right; linarith
  let g : ℝ → ℝ := fun α => f (uVecS2 ⟨h1, h2, h12⟩ α)
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro α
    dsimp [g]
    congr 1
    apply Subtype.ext
    simp [uVecS2, uVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rcases hdet with hdet1 | hdetm1
  · have hsum : (c + b) ^ 2 + (d - a) ^ 2 = 0 := by
      have hid : (c + b) ^ 2 + (d - a) ^ 2 =
          (c ^ 2 + d ^ 2) + (a ^ 2 + b ^ 2) - 2 * (a * d - b * c) := by ring
      rw [hid, hcd, hab, hdet1]
      ring
    have hcb : c = -b := by
      have h0 : (c + b) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (d - a)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hda : d = a := by
      have h0 : (d - a) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (c + b)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hfun : (fun α => f (uVecS2 ⟨h1', h2', h12'⟩ α)) = fun α => g (α + α₀) := by
      ext α
      dsimp [g]
      congr 1
      apply Subtype.ext
      change (uVec e1' e2' α : R3) = (uVec e1 e2 (α + α₀) : R3)
      congr 1
      rw [uVec, uVec, he1', he2', hcb, hda, ← hcos0, ← hsin0, Real.cos_add, Real.sin_add]
      module
    rw [hfun, intervalIntegral.integral_comp_add_right]
    simpa [zero_add, add_comm] using hg_per.intervalIntegral_add_eq α₀ 0
  · have hsum : (c - b) ^ 2 + (d + a) ^ 2 = 0 := by
      have hid : (c - b) ^ 2 + (d + a) ^ 2 =
          (c ^ 2 + d ^ 2) + (a ^ 2 + b ^ 2) + 2 * (a * d - b * c) := by ring
      rw [hid, hcd, hab, hdetm1]
      ring
    have hcb : c = b := by
      have h0 : (c - b) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (d + a)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hda : d = -a := by
      have h0 : (d + a) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (c - b)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp h0]
    have hfun : (fun α => f (uVecS2 ⟨h1', h2', h12'⟩ α)) = fun α => g (α₀ - α) := by
      ext α
      dsimp [g]
      congr 1
      apply Subtype.ext
      change (uVec e1' e2' α : R3) = (uVec e1 e2 (α₀ - α) : R3)
      congr 1
      rw [uVec, uVec, he1', he2', hcb, hda, ← hcos0, ← hsin0, Real.cos_sub, Real.sin_sub]
      module
    rw [hfun, intervalIntegral.integral_comp_sub_left]
    have hshift : α₀ - 2 * Real.pi + 2 * Real.pi = α₀ := by ring
    simpa [hshift, zero_add] using hg_per.intervalIntegral_add_eq (α₀ - 2 * Real.pi) 0

theorem greatCircleAvg_eq_of_orthonormalPair (f : S2 → ℝ) (w : S2)
    {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2) :
    greatCircleAvg f w =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 h α) := by
  unfold greatCircleAvg
  congr 1
  exact integral_uVecS2_eq_of_orthonormalPair f h (chosenPerpPair_spec w)

private def bandAvg (f : S2 → ℝ) (ε : ℝ) (w : S2) : ℝ :=
  ε⁻¹ * ∫ u : S2,
    Set.indicator {u : S2 | |inner ℝ w.1 u.1| ≤ ε} f u ∂σSphere

private lemma bandAvg_measurable_and_integral {f : S2 → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Measurable (bandAvg f ε) ∧
      ∫ w : S2, bandAvg f ε w ∂σSphere = ∫ u : S2, f u ∂σSphere := by
  let S : Set (S2 × S2) := {p | |inner ℝ p.1.1 p.2.1| ≤ ε}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun p : S2 × S2 => |inner ℝ p.1.1 p.2.1|) :=
      continuous_abs.comp
        ((continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd))
    exact isClosed_le hcont continuous_const |>.measurableSet
  let F : S2 × S2 → ℝ := S.indicator (fun p => f p.2)
  have hF_meas : Measurable F :=
    (hf.measurable.comp measurable_snd).indicator hS_meas
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hF_bound : ∀ p : S2 × S2, ‖F p‖ ≤ max C 0 := by
    intro p
    by_cases hp : p ∈ S
    · simp only [F, Set.indicator_of_mem hp]
      exact (hC p.2 (Set.mem_univ _)).trans (le_max_left _ _)
    · simp only [F, Set.indicator_of_notMem hp, norm_zero]
      exact le_max_right _ _
  have hF_int : Integrable F (σSphere.prod σSphere) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall hF_bound)
  have hF_eq : ∀ w u : S2,
      F (w, u) = Set.indicator {u : S2 | |inner ℝ w.1 u.1| ≤ ε} f u := by
    intro w u
    by_cases h : |inner ℝ w.1 u.1| ≤ ε
    · simp [F, S, h]
    · simp [F, S, h]
  have hmeas : Measurable (bandAvg f ε) := by
    have h1 : StronglyMeasurable (fun w : S2 => ∫ u : S2, F (w, u) ∂σSphere) :=
      hF_meas.stronglyMeasurable.integral_prod_right'
    have h2 : bandAvg f ε = fun w : S2 => ε⁻¹ * ∫ u : S2, F (w, u) ∂σSphere := by
      ext w
      simp [bandAvg, hF_eq]
    rw [h2]
    exact measurable_const.mul h1.measurable
  have hint : ∫ w : S2, bandAvg f ε w ∂σSphere = ∫ u : S2, f u ∂σSphere := by
    have h1 : ∫ w : S2, bandAvg f ε w ∂σSphere =
        ε⁻¹ * ∫ w : S2, ∫ u : S2, F (w, u) ∂σSphere ∂σSphere := by
      simp_rw [bandAvg, ← hF_eq]
      rw [integral_const_mul]
    rw [h1, integral_integral_swap (f := fun w u => F (w, u)) hF_int]
    have hinner : ∀ u : S2, ∫ w : S2, F (w, u) ∂σSphere = ε * f u := by
      intro u
      let B : Set S2 := {w : S2 | |inner ℝ u.1 w.1| ≤ ε}
      have hB_meas : MeasurableSet B :=
        isClosed_le (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
          continuous_const |>.measurableSet
      have hfun : (fun w : S2 => F (w, u)) = B.indicator (fun _ => f u) := by
        ext w
        have hcomm : inner ℝ w.1 u.1 = inner ℝ u.1 w.1 := real_inner_comm _ _
        by_cases h : |inner ℝ u.1 w.1| ≤ ε
        · simp [F, S, B, hcomm, h]
        · simp [F, S, B, hcomm, h]
      rw [hfun, integral_indicator_const _ hB_meas, smul_eq_mul]
      rw [Measure.real, σSphere_band_eq (mem_sphere_zero_iff_norm.mp u.2) hε0.le hε1,
        ENNReal.toReal_ofReal hε0.le]
    simp_rw [hinner]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul]
  exact ⟨hmeas, hint⟩

private lemma bandAvg_bound {f : S2 → ℝ} {C : ℝ}
    (hC : ∀ u : S2, ‖f u‖ ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : S2) :
    ‖bandAvg f ε w‖ ≤ C := by
  unfold bandAvg
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0)]
  let B : Set S2 := {u : S2 | |inner ℝ w.1 u.1| ≤ ε}
  have hB_meas : MeasurableSet B :=
    isClosed_le (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
      continuous_const |>.measurableSet
  have hle : ‖∫ u : S2, B.indicator f u ∂σSphere‖ ≤ ε * C := by
    calc ‖∫ u : S2, B.indicator f u ∂σSphere‖
        ≤ ∫ u : S2, ‖B.indicator f u‖ ∂σSphere := norm_integral_le_integral_norm _
      _ ≤ ∫ u : S2, B.indicator (fun _ => C) u ∂σSphere := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_
            (Filter.Eventually.of_forall (fun u => ?_))
          · exact (integrable_const C).indicator hB_meas
          · by_cases hu : u ∈ B
            · simp only [Set.indicator_of_mem hu]
              exact hC u
            · simp [Set.indicator_of_notMem hu]
      _ = ε * C := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, Measure.real,
            σSphere_band_eq (mem_sphere_zero_iff_norm.mp w.2) hε0.le hε1,
            ENNReal.toReal_ofReal hε0.le]
  calc ε⁻¹ * ‖∫ u : S2, B.indicator f u ∂σSphere‖
      ≤ ε⁻¹ * (ε * C) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε0.le)
    _ = C := by field_simp [hε0.ne']

private lemma integral_band_sin {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∫ ψ in (0 : ℝ)..Real.pi,
      (if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ = 2 * ε := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  set a : ℝ := Real.arccos ε
  have ha0 : 0 ≤ a := Real.arccos_nonneg ε
  have ha_half : a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hε0
  have ha_le : a ≤ Real.pi - a := by linarith
  have hpi_sub_le : Real.pi - a ≤ Real.pi := by linarith
  let S : Set ℝ := Set.Ioo (0 : ℝ) Real.pi ∩ {ψ | |Real.cos ψ| ≤ ε}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.inter
      (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
  have hind :
      ∫ ψ in Set.Ioo (0 : ℝ) Real.pi,
        (if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ =
      ∫ ψ in S, Real.sin ψ := by
    rw [← integral_indicator hS_meas, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext ψ
    by_cases h1 : ψ ∈ Set.Ioo (0 : ℝ) Real.pi
    · by_cases h2 : |Real.cos ψ| ≤ ε
      · simp [S, h1, h2]
      · simp [S, h1, h2]
    · simp [S, h1]
  rw [hind]
  have hset : (S : Set ℝ) =ᵐ[volume] Set.Ioo a (Real.pi - a) := by
    have hsub1 : Set.Ioo a (Real.pi - a) ⊆ S := by
      intro ψ hψ
      have hψ0 : 0 < ψ := lt_of_le_of_lt ha0 hψ.1
      have hψpi : ψ < Real.pi := lt_of_lt_of_le hψ.2 hpi_sub_le
      refine ⟨⟨hψ0, hψpi⟩, Set.mem_ofPred_eq.mpr (abs_le.mpr ⟨?_, ?_⟩)⟩
      · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨hψ0.le, hψpi.le⟩
          ⟨by linarith, hpi_sub_le⟩ hψ.2.le
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at h1
        exact h1
      · have h2 := Real.strictAntiOn_cos.antitoneOn ⟨ha0, by linarith⟩
          ⟨hψ0.le, hψpi.le⟩ hψ.1.le
        rw [Real.cos_arccos (by linarith) hε1] at h2
        exact h2
    have hsub2 : S ⊆ Set.Icc a (Real.pi - a) := by
      intro ψ hψ
      have habs := abs_le.mp (Set.mem_ofPred_eq.mp hψ.2)
      constructor
      · by_contra hlt
        push Not at hlt
        have := Real.strictAntiOn_cos ⟨hψ.1.1.le, hψ.1.2.le⟩ ⟨ha0, by linarith⟩ hlt
        rw [Real.cos_arccos (by linarith) hε1] at this
        linarith [habs.2]
      · by_contra hgt
        push Not at hgt
        have := Real.strictAntiOn_cos ⟨by linarith, hpi_sub_le⟩ ⟨hψ.1.1.le, hψ.1.2.le⟩ hgt
        rw [Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1] at this
        linarith [habs.1]
    have hae1 : (Set.Ioo a (Real.pi - a) : Set ℝ) ≤ᵐ[volume] (S : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub1 hx)
    have hae2a : (S : Set ℝ) ≤ᵐ[volume] (Set.Icc a (Real.pi - a) : Set ℝ) :=
      Filter.Eventually.of_forall (fun _ hx => hsub2 hx)
    have heq : Set.Ioo a (Real.pi - a) =ᵐ[volume] Set.Icc a (Real.pi - a) :=
      Ioo_ae_eq_Icc
    exact (hae2a.trans (heq.mono fun _ h => h.mpr)).antisymm hae1
  rw [Measure.restrict_congr_set hset, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha_le, integral_sin,
    Real.cos_pi_sub, Real.cos_arccos (by linarith) hε1]
  ring

private lemma linearIsometryEquivOfPerpPair_sphericalPt {w : R3} (hw : ‖w‖ = 1)
    {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (ψ ϕ : ℝ) :
    linearIsometryEquivOfPerpPair hw h (sphericalPt ψ ϕ) =
      Real.sin ψ • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w := by
  have hdecomp : sphericalPt ψ ϕ =
      (Real.sin ψ * Real.cos ϕ) • stdBasisVec 0 +
      (Real.sin ψ * Real.sin ϕ) • stdBasisVec 1 +
      Real.cos ψ • stdBasisVec 2 := by
    ext i
    fin_cases i <;> simp [sphericalPt, stdBasisVec]
  rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul,
    linearIsometryEquivOfPerpPair_e0, linearIsometryEquivOfPerpPair_e1,
    linearIsometryEquivOfPerpPair_e2]
  simp only [uVec, Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul]

private lemma bandAvg_dist_le {f : S2 → ℝ} (hf : Continuous f)
    {η δ : ℝ} (hη : 0 ≤ η) (_hδ : 0 < δ)
    (hunif : ∀ x y : S2, dist x y < δ → |f x - f y| ≤ η)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεd : 2 * ε < δ) (w : S2) :
    |bandAvg f ε w - greatCircleAvg f w| ≤ η := by
  let e1 := (chosenPerpPair w).1
  let e2 := (chosenPerpPair w).2
  have hp : IsOrthonormalPair e1 e2 := chosenPerpPair_spec w
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  let Q := linearIsometryEquivOfPerpPair hw hp
  have hband_sph :
      bandAvg f ε w =
        (1 / (4 * Real.pi * ε)) *
          ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..Real.pi,
              (if |Real.cos ψ| ≤ ε then f (sphereMap Q (sphericalPtS2 ψ ϕ)) else 0)
                * Real.sin ψ := by
    unfold bandAvg
    rw [← integral_comp_sphereMap Q]
    let g : S2 → ℝ := fun u =>
      Set.indicator {u : S2 | |inner ℝ w.1 u.1| ≤ ε} f (sphereMap Q u)
    have hg_int : Integrable g σSphere := by
      have hB_meas : MeasurableSet {u : S2 | |inner ℝ w.1 u.1| ≤ ε} :=
        isClosed_le (continuous_abs.comp (continuous_const.inner continuous_subtype_val))
          continuous_const |>.measurableSet
      have hmeas : Measurable g :=
        (hf.measurable.indicator hB_meas).comp (continuous_sphereMap Q).measurable
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
      refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0)
        (Filter.Eventually.of_forall (fun u => ?_))
      dsimp [g]
      by_cases hu : sphereMap Q u ∈ {u : S2 | |inner ℝ w.1 u.1| ≤ ε}
      · simp only [Set.indicator_of_mem hu]
        exact (hC _ (Set.mem_univ _)).trans (le_max_left _ _)
      · simp only [Set.indicator_of_notMem hu, abs_zero]
        exact le_max_right C 0
    change ε⁻¹ * ∫ u : S2, g u ∂σSphere = _
    rw [integral_σSphere_eq_spherical hg_int, ← mul_assoc]
    congr 1
    · field_simp [hε0.ne', Real.pi_pos.ne']
    · refine intervalIntegral.integral_congr (fun ϕ _ => ?_)
      refine intervalIntegral.integral_congr (fun ψ _ => ?_)
      dsimp [g]
      have hinner : inner ℝ w.1 (Q (sphericalPt ψ ϕ)) = Real.cos ψ := by
        rw [← linearIsometryEquivOfPerpPair_e2 hw hp, Q.inner_map_map, inner_stdBasisVec]
        exact sphericalPt_two ψ ϕ
      by_cases h : |Real.cos ψ| ≤ ε
      · have hmem : sphereMap Q (sphericalPtS2 ψ ϕ) ∈ {u : S2 | |inner ℝ w.1 u.1| ≤ ε} := by
          simpa [sphereMap_coe, hinner] using h
        simp [Set.indicator_of_mem hmem, h]
      · have hmem : sphereMap Q (sphericalPtS2 ψ ϕ) ∉ {u : S2 | |inner ℝ w.1 u.1| ≤ ε} := by
          simpa [sphereMap_coe, hinner] using h
        simp [Set.indicator_of_notMem hmem, h]
  have hgc_sph :
      greatCircleAvg f w =
        (1 / (4 * Real.pi * ε)) *
          ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..Real.pi,
              (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ := by
    unfold greatCircleAvg
    have hinner : ∀ ϕ : ℝ,
        ∫ ψ in (0 : ℝ)..Real.pi,
          (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ =
        (2 * ε) * f (uVecS2 hp ϕ) := by
      intro ϕ
      have heq :
          (fun ψ : ℝ => (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ) =
          fun ψ : ℝ => f (uVecS2 hp ϕ) *
            ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) := by
        ext ψ
        split_ifs <;> ring
      rw [heq, intervalIntegral.integral_const_mul, integral_band_sin hε0.le hε1]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1
    field_simp [hε0.ne', Real.pi_pos.ne']
    norm_num
  rw [hband_sph, hgc_sph, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi * ε))]
  let A_fn : ℝ → ℝ → ℝ := fun ϕ ψ =>
    (if |Real.cos ψ| ≤ ε then f (sphereMap Q (sphericalPtS2 ψ ϕ)) else 0) * Real.sin ψ
  let B_fn : ℝ → ℝ → ℝ := fun ϕ ψ =>
    (if |Real.cos ψ| ≤ ε then f (uVecS2 hp ϕ) else 0) * Real.sin ψ
  have hIntA_ψ : ∀ ϕ : ℝ, IntervalIntegrable (A_fn ϕ) volume 0 Real.pi := by
    intro ϕ
    have hmeas : Measurable (A_fn ϕ) := by
      have h1 : Measurable (fun ψ : ℝ => f (sphereMap Q (sphericalPtS2 ψ ϕ))) := by
        have heq : (fun ψ : ℝ => f (sphereMap Q (sphericalPtS2 ψ ϕ))) =
            (f ∘ sphereMap Q ∘ (fun p : ℝ × ℝ => sphericalPtS2 p.1 p.2)) ∘
              (fun ψ : ℝ => (ψ, ϕ)) := rfl
        rw [heq]
        exact ((hf.comp ((continuous_sphereMap Q).comp continuous_sphericalPtS2)).measurable).comp
          (measurable_id.prodMk measurable_const)
      have hS : MeasurableSet {ψ : ℝ | |Real.cos ψ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
      exact (h1.piecewise hS measurable_const).mul Real.continuous_sin.measurable
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall (fun ψ => ?_))
    dsimp [A_fn]
    rw [abs_mul]
    have hsin1 : |Real.sin ψ| ≤ 1 := Real.abs_sin_le_one ψ
    split_ifs
    · calc |f (sphereMap Q (sphericalPtS2 ψ ϕ))| * |Real.sin ψ|
          ≤ max C 0 * 1 := mul_le_mul ((hC _ (Set.mem_univ _)).trans (le_max_left _ _))
            hsin1 (abs_nonneg _) (le_max_right _ _)
        _ = max C 0 := mul_one _
    · simp
  have hIntB_ψ : ∀ ϕ : ℝ, IntervalIntegrable (B_fn ϕ) volume 0 Real.pi := by
    intro ϕ
    have hmeas : Measurable (B_fn ϕ) := by
      have hS : MeasurableSet {ψ : ℝ | |Real.cos ψ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
      exact (measurable_const.piecewise hS measurable_const).mul Real.continuous_sin.measurable
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable |f (uVecS2 hp ϕ)|
      (Filter.Eventually.of_forall (fun ψ => ?_))
    dsimp [B_fn]
    rw [abs_mul]
    split_ifs
    · calc |f (uVecS2 hp ϕ)| * |Real.sin ψ| ≤ |f (uVecS2 hp ϕ)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψ) (abs_nonneg _)
        _ = |f (uVecS2 hp ϕ)| := mul_one _
    · simp
  have hIntA_ϕ : IntervalIntegrable
    (fun ϕ => ∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) volume 0 (2 * Real.pi) := by
    have hcont : Continuous (fun p : ℝ × ℝ => f (sphereMap Q (sphericalPtS2 p.2 p.1))) := by
      have heq : (fun p : ℝ × ℝ => f (sphereMap Q (sphericalPtS2 p.2 p.1))) =
          (f ∘ sphereMap Q) ∘ sphMap := rfl
      rw [heq]
      exact (hf.comp (continuous_sphereMap Q)).comp continuous_sphMap
    have hS : MeasurableSet {p : ℝ × ℝ | |Real.cos p.2| ≤ ε} :=
      (isClosed_le (continuous_abs.comp (Real.continuous_cos.comp continuous_snd))
        continuous_const).measurableSet
    have hmeas : Measurable (fun p : ℝ × ℝ => A_fn p.1 p.2) :=
      (hcont.measurable.piecewise hS measurable_const).mul
        (Real.continuous_sin.comp continuous_snd).measurable
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    have hmeas_ϕ : Measurable (fun ϕ : ℝ => ∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact hmeas.stronglyMeasurable.integral_prod_right'.measurable
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas_ϕ.aestronglyMeasurable (Real.pi * max C 0)
      (Filter.Eventually.of_forall (fun ϕ => ?_))
    rw [Real.norm_eq_abs]
    have hle := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) Real.pi_pos.le (f := A_fn ϕ)
    refine hle.trans ?_
    have hbound : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi, |A_fn ϕ ψ| ≤ max C 0 := by
      intro ψ _
      dsimp [A_fn]
      rw [abs_mul]
      split_ifs
      · calc |f (sphereMap Q (sphericalPtS2 ψ ϕ))| * |Real.sin ψ|
            ≤ max C 0 * 1 := mul_le_mul ((hC _ (Set.mem_univ _)).trans (le_max_left _ _))
              (Real.abs_sin_le_one ψ) (abs_nonneg _) (le_max_right _ _)
          _ = max C 0 := mul_one _
      · simp
    calc ∫ ψ in (0 : ℝ)..Real.pi, |A_fn ϕ ψ|
        ≤ ∫ _ in (0 : ℝ)..Real.pi, max C 0 :=
          intervalIntegral.integral_mono_on Real.pi_pos.le (hIntA_ψ ϕ).abs
            intervalIntegrable_const hbound
      _ = Real.pi * max C 0 := by simp [smul_eq_mul]
  have hIntB_ϕ : IntervalIntegrable
    (fun ϕ => ∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ) volume 0 (2 * Real.pi) := by
    have heq : (fun ϕ => ∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ) =
        fun ϕ => (2 * ε) * f (uVecS2 hp ϕ) := by
      ext ϕ
      have h1 : B_fn ϕ = fun ψ => f (uVecS2 hp ϕ) *
        ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) := by
        ext ψ; dsimp [B_fn]; split_ifs <;> ring
      rw [h1, intervalIntegral.integral_const_mul, integral_band_sin hε0.le hε1]; ring
    rw [heq]
    have hcont_u : Continuous (fun ϕ : ℝ => uVecS2 hp ϕ) := by
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun ϕ : ℝ => Real.cos ϕ • (e1 : R3) + Real.sin ϕ • (e2 : R3))
      exact (Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)
    exact (continuous_const.mul (hf.comp hcont_u)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hIntA_ϕ hIntB_ϕ]
  have hinner_diff : ∀ ϕ : ℝ,
      |(∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ)| ≤
        (2 * ε) * η := by
    intro ϕ
    rw [← intervalIntegral.integral_sub (hIntA_ψ ϕ) (hIntB_ψ ϕ)]
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    have hpt : ∀ ψ ∈ Set.Icc (0 : ℝ) Real.pi,
        |A_fn ϕ ψ - B_fn ϕ ψ| ≤
          η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) := by
      intro ψ hψ
      have hsin0 : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 hψ.2
      dsimp [A_fn, B_fn]
      by_cases hcos : |Real.cos ψ| ≤ ε
      · simp only [ite_eq_left hcos, one_mul, ← sub_mul, abs_mul, abs_of_nonneg hsin0]
        have hdist : dist (sphereMap Q (sphericalPtS2 ψ ϕ)) (uVecS2 hp ϕ) < δ := by
          change ‖Q (sphericalPt ψ ϕ) - (uVec e1 e2 ϕ : R3)‖ < δ
          rw [linearIsometryEquivOfPerpPair_sphericalPt hw hp ψ ϕ]
          have hsub :
              Real.sin ψ • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1 - (uVec e1 e2 ϕ : R3) =
                (Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1 := by
            rw [sub_smul, one_smul]; abel
          rw [hsub]
          have horth : inner ℝ ((Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3)) (Real.cos ψ • w.1) = 0 := by
            rw [inner_smul_left, inner_smul_right]
            have hmem : (uVec e1 e2 ϕ : R3) ∈ Perp w.1 := (uVec e1 e2 ϕ).2
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
            simp [hmem]
          have hsq :
              ‖(Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1‖ ^ 2 ≤ 2 * ε ^ 2 := by
            rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              norm_uVec hp ϕ, hw, mul_one, mul_one, sq_abs, sq_abs]
            have hsc : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
            have hsin1 : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
            have hcos_sq : Real.cos ψ ^ 2 ≤ ε ^ 2 := by
              rw [← sq_abs (Real.cos ψ)]
              exact sq_le_sq' (by linarith [abs_nonneg (Real.cos ψ)]) hcos
            nlinarith
          have hnonneg : 0 ≤ ‖(Real.sin ψ - 1) • (uVec e1 e2 ϕ : R3) + Real.cos ψ • w.1‖ :=
            norm_nonneg _
          nlinarith
        have hdiff : |f (sphereMap Q (sphericalPtS2 ψ ϕ)) - f (uVecS2 hp ϕ)| ≤ η :=
          hunif _ _ hdist
        exact mul_le_mul_of_nonneg_right hdiff hsin0
      · simp [hcos]
    have hIntRHS : IntervalIntegrable
        (fun ψ => η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ))
        volume 0 Real.pi := by
      have hS : MeasurableSet {ψ : ℝ | |Real.cos ψ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp Real.continuous_cos) continuous_const).measurableSet
      have hmeas : Measurable (fun ψ : ℝ =>
          η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ)) :=
        measurable_const.mul ((measurable_const.piecewise hS measurable_const).mul
          Real.continuous_sin.measurable)
      rw [intervalIntegrable_iff]
      have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Real.pi)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound hmeas.aestronglyMeasurable η
        (Filter.Eventually.of_forall (fun ψ => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη, abs_mul]
      split_ifs
      · simp only [abs_one, one_mul]
        calc η * |Real.sin ψ| ≤ η * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψ) hη
          _ = η := mul_one _
      · simp [hη]
    calc ∫ ψ in (0 : ℝ)..Real.pi, |A_fn ϕ ψ - B_fn ϕ ψ|
        ≤ ∫ ψ in (0 : ℝ)..Real.pi,
            η * ((if |Real.cos ψ| ≤ ε then (1 : ℝ) else 0) * Real.sin ψ) :=
          intervalIntegral.integral_mono_on Real.pi_pos.le ((hIntA_ψ ϕ).sub (hIntB_ψ ϕ)).abs
            hIntRHS hpt
      _ = η * (2 * ε) := by
          rw [intervalIntegral.integral_const_mul, integral_band_sin hε0.le hε1]
      _ = (2 * ε) * η := mul_comm _ _
  have houter :
      |∫ ϕ in (0 : ℝ)..(2 * Real.pi),
        ((∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ))| ≤
        (2 * Real.pi) * ((2 * ε) * η) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
    calc ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
            |(∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ)|
        ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * ε) * η :=
          intervalIntegral.integral_mono_on (by positivity) (hIntA_ϕ.sub hIntB_ϕ).abs
            intervalIntegrable_const (fun ϕ _ => hinner_diff ϕ)
      _ = (2 * Real.pi) * ((2 * ε) * η) := by simp [smul_eq_mul]; ring
  calc (1 / (4 * Real.pi * ε)) *
        |∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ((∫ ψ in (0 : ℝ)..Real.pi, A_fn ϕ ψ) - (∫ ψ in (0 : ℝ)..Real.pi, B_fn ϕ ψ))|
      ≤ (1 / (4 * Real.pi * ε)) * ((2 * Real.pi) * ((2 * ε) * η)) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = η := by field_simp [hε0.ne', Real.pi_pos.ne']; ring

theorem greatCircleAvg_measurable_and_integral {f : S2 → ℝ} (hf : Continuous f) :
    Measurable (greatCircleAvg f) ∧
      Integrable (greatCircleAvg f) σSphere ∧
      ∫ w : S2, greatCircleAvg f w ∂σSphere = ∫ u : S2, f u ∂σSphere := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_le : ∀ n, ε n ≤ 1 := fun n => by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    convert h.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext n
    dsimp [ε]
    push_cast
    ring
  have hmeas_n : ∀ n, Measurable (bandAvg f (ε n)) := fun n =>
    (bandAvg_measurable_and_integral hf (hε_pos n) (hε_le n)).1
  have hint_n : ∀ n, ∫ w : S2, bandAvg f (ε n) w ∂σSphere = ∫ u : S2, f u ∂σSphere := fun n =>
    (bandAvg_measurable_and_integral hf (hε_pos n) (hε_le n)).2
  have hunif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  have htendsto : ∀ w : S2,
      Filter.Tendsto (fun n => bandAvg f (ε n) w) Filter.atTop (𝓝 (greatCircleAvg f w)) := by
    intro w
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif (η / 2) (half_pos hη)
    have hev : ∀ᶠ n in Filter.atTop, ε n < δ / 2 :=
      hε_tendsto.eventually (Iio_mem_nhds (half_pos hδ))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hle := bandAvg_dist_le hf (half_pos hη).le hδ
      (fun x y hxy => (hδ_unif hxy).le) (hε_pos n) (hε_le n) (by linarith [hN n hn]) w
    linarith
  have hmeas : Measurable (greatCircleAvg f) :=
    measurable_of_tendsto_metrizable hmeas_n (tendsto_pi_nhds.mpr htendsto)
  obtain ⟨C0, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ := max C0 0
  have hC_bound : ∀ u : S2, ‖f u‖ ≤ C := fun u => (hC0 u (Set.mem_univ _)).trans (le_max_left _ _)
  have hbound_n : ∀ n, ∀ᵐ w ∂σSphere, ‖bandAvg f (ε n) w‖ ≤ C := fun n =>
    Filter.Eventually.of_forall (fun w => bandAvg_bound hC_bound (hε_pos n) (hε_le n) w)
  have hbound_lim : ∀ w : S2, ‖greatCircleAvg f w‖ ≤ C := fun w =>
    le_of_tendsto (htendsto w).norm
      (Filter.Eventually.of_forall (fun n => bandAvg_bound hC_bound (hε_pos n) (hε_le n) w))
  have hint_gc : Integrable (greatCircleAvg f) σSphere :=
    Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall hbound_lim)
  have hlim_int : Filter.Tendsto (fun n => ∫ w : S2, bandAvg f (ε n) w ∂σSphere) Filter.atTop
      (𝓝 (∫ w : S2, greatCircleAvg f w ∂σSphere)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hmeas_n n).aestronglyMeasurable) (integrable_const C) hbound_n
      (Filter.Eventually.of_forall htendsto)
  have hconst_int : Filter.Tendsto (fun n => ∫ w : S2, bandAvg f (ε n) w ∂σSphere) Filter.atTop
      (𝓝 (∫ u : S2, f u ∂σSphere)) := by
    simp_rw [hint_n]
    exact tendsto_const_nhds
  exact ⟨hmeas, hint_gc, tendsto_nhds_unique hlim_int hconst_int⟩

theorem greatCircleAvg_measurable {f : S2 → ℝ} (hf : Continuous f) :
    Measurable (greatCircleAvg f) :=
  (greatCircleAvg_measurable_and_integral hf).1

theorem greatCircleAvg_integrable {f : S2 → ℝ} (hf : Continuous f) :
    Integrable (greatCircleAvg f) σSphere :=
  (greatCircleAvg_measurable_and_integral hf).2.1

theorem greatCircleAvg_integral {f : S2 → ℝ} (hf : Continuous f) :
    ∫ w : S2, greatCircleAvg f w ∂σSphere = ∫ u : S2, f u ∂σSphere :=
  (greatCircleAvg_measurable_and_integral hf).2.2

end

end Hadwiger3D

end

/- Background · Polytope · Approx -/
section

open Set Metric
open scoped Topology Pointwise

namespace Hadwiger3D

noncomputable section

structure IrredundantPolytope where
  M : ℕ
  hM : 4 ≤ M
  n : Fin M → R3
  hn : ∀ i, ‖n i‖ = 1
  b : Fin M → ℝ
  hb : ∀ i, 0 < b i
  compact : IsCompact {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i}
  irredundant : ∀ i : Fin M,
    ∃ x : R3, (∀ j, j ≠ i → inner ℝ (n j) x ≤ b j) ∧ b i < inner ℝ (n i) x

def IrredundantPolytope.carrier (P : IrredundantPolytope) : Set R3 :=
  {x : R3 | ∀ i, inner ℝ (P.n i) x ≤ P.b i}

def IrredundantPolytope.facet (P : IrredundantPolytope) (i : Fin P.M) : Set R3 :=
  P.carrier ∩ {x : R3 | inner ℝ (P.n i) x = P.b i}

def IrredundantPolytope.edgeSegment (P : IrredundantPolytope) (i j : Fin P.M) : Set R3 :=
  P.carrier ∩ {x : R3 | inner ℝ (P.n i) x = P.b i ∧ inner ℝ (P.n j) x = P.b j}

def IrredundantPolytope.IsEdge (P : IrredundantPolytope) (i j : Fin P.M) : Prop :=
  i < j ∧ ∃ p q : R3, p ≠ q ∧ P.edgeSegment i j = segment ℝ p q

def IrredundantPolytope.dihedralAngle (P : IrredundantPolytope) (i j : Fin P.M) : ℝ :=
  Real.arccos (inner ℝ (P.n i) (P.n j))

def IrredundantPolytope.genDirs (P : IrredundantPolytope) : Set S2 :=
  {ξ : S2 | ∀ i : Fin P.M, inner ℝ (P.n i) ξ.1 ≠ 0}

lemma IrredundantPolytope.mem_interior_iff (P : IrredundantPolytope) (x : R3) :
    x ∈ interior P.carrier ↔ ∀ i : Fin P.M, inner ℝ (P.n i) x < P.b i := by
  constructor
  · intro hx i
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨r, hr, hball⟩
    have hy : x + (r / 2) • P.n i ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith), P.hn i, mul_one]
      linarith
    have hmem : x + (r / 2) • P.n i ∈ P.carrier := hball hy
    have hi := hmem i
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, P.hn i] at hi
    linarith
  · intro hlt
    have hopen : IsOpen {y : R3 | ∀ i : Fin P.M, inner ℝ (P.n i) y < P.b i} := by
      have heq : {y : R3 | ∀ i : Fin P.M, inner ℝ (P.n i) y < P.b i} =
          ⋂ i : Fin P.M, {y : R3 | inner ℝ (P.n i) y < P.b i} := by
        ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hsub : {y : R3 | ∀ i : Fin P.M, inner ℝ (P.n i) y < P.b i} ⊆ P.carrier :=
      fun y hy i => le_of_lt (hy i)
    exact interior_maximal hsub hopen hlt

lemma IrredundantPolytope.zero_mem_interior (P : IrredundantPolytope) :
    (0 : R3) ∈ interior P.carrier := by
  rw [P.mem_interior_iff]
  intro i
  rw [inner_zero_right]
  exact P.hb i

lemma IrredundantPolytope.carrier_isConvexBody (P : IrredundantPolytope) :
    IsConvexBody P.carrier := by
  refine ⟨P.compact, ?_, ⟨0, P.zero_mem_interior⟩⟩
  intro x hx y hy a b ha hb hab i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc a * inner ℝ (P.n i) x + b * inner ℝ (P.n i) y
      ≤ a * P.b i + b * P.b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b) * P.b i := by ring
    _ = P.b i := by rw [hab, one_mul]

lemma IrredundantPolytope.mem_frontier_iff (P : IrredundantPolytope) (x : R3) :
    x ∈ frontier P.carrier ↔ x ∈ P.carrier ∧ ∃ i : Fin P.M, inner ℝ (P.n i) x = P.b i := by
  have hcl : IsClosed P.carrier := P.compact.isClosed
  rw [frontier, hcl.closure_eq, Set.mem_sdiff, P.mem_interior_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    exact ⟨hx, i, le_antisymm (hx i) hi⟩
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, ?_⟩
    push Not
    exact ⟨i, le_of_eq hi.symm⟩

private lemma exists_unit_strict_sep {K : Set R3} (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (hKne : K.Nonempty) {y : R3} (hy : y ∉ K) :
    ∃ (n : R3) (b : ℝ), ‖n‖ = 1 ∧ (∀ x ∈ K, inner ℝ n x < b) ∧ b < inner ℝ n y := by
  obtain ⟨f, u, hfu, huy⟩ := geometric_hahn_banach_closed_point hKconv hKc hy
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hfv : ∀ z : R3, f z = inner ℝ v z := fun z =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := R3) (y := f) (x := z)).symm
  have hv_ne : v ≠ 0 := by
    intro hv0
    rcases hKne with ⟨x₀, hx₀⟩
    have h1 : f y = 0 := by rw [hfv, hv0, inner_zero_left]
    have h2 : f x₀ = 0 := by rw [hfv, hv0, inner_zero_left]
    linarith [hfu x₀ hx₀]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ‖v‖⁻¹ * u, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  · intro x hx
    rw [inner_smul_left, RCLike.conj_to_real, ← hfv x]
    exact mul_lt_mul_of_pos_left (hfu x hx) (inv_pos.mpr hv_pos)
  · rw [inner_smul_left, RCLike.conj_to_real, ← hfv y]
    exact mul_lt_mul_of_pos_left huy (inv_pos.mpr hv_pos)

private lemma four_le_of_compact_halfspaces {m : ℕ} (n : Fin m → R3) (b : Fin m → ℝ)
    (hb : ∀ i, 0 < b i) (hcomp : IsCompact {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i}) :
    4 ≤ m := by
  by_contra hlt
  push Not at hlt
  let L : R3 →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i => inner ℝ (n i) x
      map_add' := fun x y => by ext i; exact inner_add_right _ _ _
      map_smul' := fun r x => by ext i; exact inner_smul_right _ _ _ }
  have hex : ∃ v : R3, v ≠ 0 ∧ ∀ i : Fin m, inner ℝ (n i) v ≤ 0 := by
    by_cases hinj : Function.Injective L
    · have hle : Module.finrank ℝ R3 ≤ Module.finrank ℝ (Fin m → ℝ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      rw [finrank_euclideanSpace_fin, Module.finrank_pi] at hle
      simp only [Fintype.card_fin] at hle
      have hm3 : m = 3 := by omega
      have hsurj : Function.Surjective L := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin, Module.finrank_pi]
        simp [hm3]
      obtain ⟨v, hv⟩ := hsurj (fun _ => -1)
      have hv0 : v ≠ 0 := by
        intro h
        have h0 : L v ⟨0, by omega⟩ = -1 := congrFun hv ⟨0, by omega⟩
        rw [h, map_zero] at h0
        norm_num at h0
      refine ⟨v, hv0, fun i => ?_⟩
      have hi : L v i = -1 := congrFun hv i
      change inner ℝ (n i) v = -1 at hi
      linarith
    · rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hinj
      rcases hinj with ⟨v, hvker, hv0⟩
      refine ⟨v, hv0, fun i => ?_⟩
      have hi : L v i = 0 := congrFun hvker i
      change inner ℝ (n i) v = 0 at hi
      linarith
  rcases hex with ⟨v, hv0, hvle⟩
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : R3)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have htpos : 0 < t := div_pos (by positivity) hvpos
  have hmem : t • v ∈ {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i} := by
    intro i
    rw [inner_smul_right]
    have h1 : t * inner ℝ (n i) v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le (hvle i)
    linarith [hb i]
  have hnorm : ‖t • v‖ ≤ R := by
    have := hR hmem
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  rw [norm_smul, Real.norm_of_nonneg htpos.le] at hnorm
  have heq : t * ‖v‖ = max R 0 + 1 := div_mul_cancel₀ _ hvpos.ne'
  linarith [le_max_left R 0]

private lemma prune_to_irredundant :
    ∀ (m : ℕ) (n : Fin m → R3) (_ : ∀ i, ‖n i‖ = 1) (b : Fin m → ℝ) (_ : ∀ i, 0 < b i),
      IsCompact {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i} →
      ∃ P : IrredundantPolytope, P.carrier = {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i} := by
  intro m
  induction m with
  | zero =>
    intro n _ b hb hcomp
    exfalso
    have := four_le_of_compact_halfspaces n b hb hcomp
    omega
  | succ m ih =>
    intro n hn b hb hcomp
    by_cases hirr : ∀ i : Fin (m + 1),
        ∃ x : R3, (∀ j, j ≠ i → inner ℝ (n j) x ≤ b j) ∧ b i < inner ℝ (n i) x
    · refine ⟨⟨m + 1, four_le_of_compact_halfspaces n b hb hcomp, n, hn, b, hb, hcomp, hirr⟩, rfl⟩
    · push Not at hirr
      rcases hirr with ⟨i₀, hi₀⟩
      let n' : Fin m → R3 := fun j => n (i₀.succAbove j)
      let b' : Fin m → ℝ := fun j => b (i₀.succAbove j)
      have heq : {x : R3 | ∀ j : Fin m, inner ℝ (n' j) x ≤ b' j} =
          {x : R3 | ∀ i : Fin (m + 1), inner ℝ (n i) x ≤ b i} := by
        ext x
        constructor
        · intro hx i
          by_cases h : i = i₀
          · subst h
            exact hi₀ x fun j hj => by
              obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
              exact hx k
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
            exact hx k
        · intro hx j
          exact hx (i₀.succAbove j)
      have hcomp' : IsCompact {x : R3 | ∀ j : Fin m, inner ℝ (n' j) x ≤ b' j} := by rwa [heq]
      obtain ⟨P, hP⟩ := ih n' (fun j => hn _) b' (fun j => hb _) hcomp'
      exact ⟨P, hP.trans heq⟩

theorem exists_outer_irredundant_polytope {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : IrredundantPolytope, K ⊆ P.carrier ∧ P.carrier ⊆ (1 + ε) • K ∧
      (∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K) := by
  have h1ε : 0 < 1 + ε := by linarith
  let K' : Set R3 := (fun x : R3 => (1 + ε) • x) '' K
  have hK'comp : IsCompact K' :=
    hK.1.image (((continuous_const : Continuous fun _ : R3 => 1 + ε)).smul continuous_id)
  have hK'closed : IsClosed K' := hK'comp.isClosed
  have hK'conv : Convex ℝ K' := hK.2.1.smul (1 + ε)
  have hK_sub_int : K ⊆ interior K' := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    rcases h0 with ⟨δ, hδ, hball⟩
    intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ε * δ, mul_pos hε hδ, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hz : ε⁻¹ • (y - x) ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      calc ε⁻¹ * ‖y - x‖ < ε⁻¹ * (ε * δ) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hε)
        _ = δ := by field_simp
    have hconv : (1 + ε)⁻¹ • x + (ε / (1 + ε)) • (ε⁻¹ • (y - x)) ∈ K := by
      refine hK.2.1 hx hz (inv_nonneg.mpr h1ε.le) (div_nonneg hε.le h1ε.le) ?_
      field_simp
    refine ⟨(1 + ε)⁻¹ • x + (ε / (1 + ε)) • (ε⁻¹ • (y - x)), hconv, ?_⟩
    dsimp only
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have h1 : (1 + ε) * (1 + ε)⁻¹ = 1 := mul_inv_cancel₀ h1ε.ne'
    have h2 : (1 + ε) * (ε / (1 + ε)) * ε⁻¹ = 1 := by field_simp
    rw [h1, h2, one_smul, one_smul, add_sub_cancel]
  have h0K : (0 : R3) ∈ K := interior_subset h0
  have h0K'_int : (0 : R3) ∈ interior K' := hK_sub_int h0K
  have hfr_comp : IsCompact (frontier K') := hK'comp.of_isClosed_subset isClosed_frontier
    (by rw [frontier, hK'closed.closure_eq]; exact sdiff_subset)
  have hsep : ∀ y ∈ frontier K', ∃ (n : R3) (b : ℝ),
      ‖n‖ = 1 ∧ 0 < b ∧ (∀ x ∈ K, inner ℝ n x < b) ∧ b < inner ℝ n y := by
    intro y hy
    have hy_notK : y ∉ K := fun h => hy.2 (hK_sub_int h)
    obtain ⟨n, b, hn, hKb, hby⟩ := exists_unit_strict_sep hK.1.isClosed hK.2.1 ⟨0, h0K⟩ hy_notK
    have hbpos : 0 < b := by
      have := hKb 0 h0K
      rwa [inner_zero_right] at this
    exact ⟨n, b, hn, hbpos, hKb, hby⟩
  choose nf bf hnf hbf hKbf hbyf using fun y : frontier K' => hsep y.1 y.2
  have hcover : frontier K' ⊆ ⋃ y : frontier K', {z : R3 | bf y < inner ℝ (nf y) z} :=
    fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hbyf ⟨y, hy⟩⟩
  have hopen : ∀ y : frontier K', IsOpen {z : R3 | bf y < inner ℝ (nf y) z} := fun y =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  obtain ⟨s, hs⟩ := hfr_comp.elim_finite_subcover _ hopen hcover
  let e : Fin s.card ≃ s := s.equivFin.symm
  let n0 : Fin s.card → R3 := fun i => nf (e i).1
  let b0 : Fin s.card → ℝ := fun i => bf (e i).1
  have hn0 : ∀ i, ‖n0 i‖ = 1 := fun i => hnf (e i).1
  have hb0 : ∀ i, 0 < b0 i := fun i => hbf (e i).1
  let Q : Set R3 := {z : R3 | ∀ i : Fin s.card, inner ℝ (n0 i) z ≤ b0 i}
  have hK_sub_Q : K ⊆ Q := fun x hx i => le_of_lt (hKbf (e i).1 x hx)
  have hQ_sub_K' : Q ⊆ K' := by
    intro z hz
    by_contra hz_not
    let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ t • z ∈ K'}
    have h0T : (0 : ℝ) ∈ T := ⟨le_refl 0, zero_le_one, by simpa using interior_subset h0K'_int⟩
    have hTbdd : BddAbove T := ⟨1, fun t ht => ht.2.1⟩
    let tstar : ℝ := sSup T
    have htstar_pos : 0 < tstar := by
      have h0K' : (0 : R3) ∈ K' := interior_subset h0K'_int
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0K'_int
      rcases h0K'_int with ⟨r, hr, hbr⟩
      have hz0 : z ≠ 0 := fun h0z => by rw [h0z] at hz_not; exact hz_not h0K'
      let t₁ : ℝ := min (1 / 2) (r / (2 * ‖z‖))
      have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (div_pos hr (by positivity))
      have ht₁_mem : t₁ ∈ T := by
        refine ⟨ht₁_pos.le, le_trans (min_le_left _ _) (by norm_num), hbr ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₁_pos.le]
        have hle : t₁ ≤ r / (2 * ‖z‖) := min_le_right _ _
        have hmul : t₁ * ‖z‖ ≤ r / 2 := by
          calc t₁ * ‖z‖ ≤ (r / (2 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
            _ = r / 2 := by field_simp
        linarith
      exact lt_of_lt_of_le ht₁_pos (le_csSup hTbdd ht₁_mem)
    have htstar_le1 : tstar ≤ 1 := csSup_le ⟨0, h0T⟩ (fun t ht => ht.2.1)
    have htstar_mem_K' : tstar • z ∈ K' := by
      have hTclosed : IsClosed T := by
        have h1 : IsClosed {t : ℝ | 0 ≤ t ∧ t ≤ 1} := isClosed_Icc
        have h2 : IsClosed {t : ℝ | t • z ∈ K'} :=
          hK'closed.preimage (continuous_id.smul continuous_const)
        convert h1.inter h2 using 1
        ext t; simp [T, and_assoc]
      exact (hTclosed.csSup_mem ⟨0, h0T⟩ hTbdd).2.2
    have htstar_lt1 : tstar < 1 := by
      refine lt_of_le_of_ne htstar_le1 fun h1 => ?_
      rw [h1, one_smul] at htstar_mem_K'
      exact hz_not htstar_mem_K'
    have htstar_fr : tstar • z ∈ frontier K' := by
      rw [frontier, hK'closed.closure_eq]
      refine ⟨htstar_mem_K', fun hint => ?_⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      rcases hint with ⟨r, hr, hbr⟩
      have hz0 : z ≠ 0 := fun h0z => by rw [h0z] at hz_not; exact hz_not (interior_subset h0K'_int)
      let δ : ℝ := min ((1 - tstar) / 2) (r / (2 * ‖z‖))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr (by positivity))
      have hmemT : tstar + δ ∈ T := by
        refine ⟨by linarith, by linarith [min_le_left ((1 - tstar) / 2) (r / (2 * ‖z‖))], hbr ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ_pos.le]
        have hle : δ ≤ r / (2 * ‖z‖) := min_le_right _ _
        have hmul : δ * ‖z‖ ≤ r / 2 := by
          calc δ * ‖z‖ ≤ (r / (2 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
            _ = r / 2 := by field_simp
        linarith
      linarith [le_csSup hTbdd hmemT]
    have hcov := hs htstar_fr
    simp only [mem_iUnion, exists_prop] at hcov
    rcases hcov with ⟨y, hys, hygt⟩
    let i : Fin s.card := e.symm ⟨y, hys⟩
    have hi_eq : e i = ⟨y, hys⟩ := e.apply_symm_apply ⟨y, hys⟩
    have hgt : b0 i < inner ℝ (n0 i) (tstar • z) := by simpa [b0, n0, hi_eq] using hygt
    rw [inner_smul_right] at hgt
    have hle := hz i
    have hbpos := hb0 i
    nlinarith
  have hQclosed : IsClosed Q := by
    have heq : Q = ⋂ i : Fin s.card, {z : R3 | inner ℝ (n0 i) z ≤ b0 i} := by ext z; simp [Q]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_const.inner continuous_id) continuous_const
  have hQcomp : IsCompact Q := hK'comp.of_isClosed_subset hQclosed hQ_sub_K'
  obtain ⟨P, hPeq⟩ := prune_to_irredundant s.card n0 hn0 b0 hb0 hQcomp
  refine ⟨P, by rwa [hPeq], ?_, ?_⟩
  · intro x hx
    rw [hPeq] at hx
    exact hQ_sub_K' hx
  · intro x hx
    rw [hPeq] at hx
    rcases hQ_sub_K' hx with ⟨w, hwK, rfl⟩
    dsimp only
    rwa [smul_smul, inv_mul_cancel₀ h1ε.ne', one_smul]

end

end Hadwiger3D

end

/- Background · Polytope · Combinatorics -/
section

open Set Metric
open scoped Topology

namespace Hadwiger3D

noncomputable section

def IrredundantPolytope.activeSet (P : IrredundantPolytope) (x : R3) : Finset (Fin P.M) :=
  Finset.univ.filter (fun i => inner ℝ (P.n i) x = P.b i)

lemma IrredundantPolytope.mem_activeSet (P : IrredundantPolytope) (x : R3) (i : Fin P.M) :
    i ∈ P.activeSet x ↔ inner ℝ (P.n i) x = P.b i := by
  simp [IrredundantPolytope.activeSet]

def IrredundantPolytope.vertices (P : IrredundantPolytope) : Set R3 :=
  {x ∈ P.carrier | 3 ≤ (P.activeSet x).card}

lemma IrredundantPolytope.n_injective (P : IrredundantPolytope) : Function.Injective P.n := by
  intro i j hij
  by_contra hne
  rcases le_total (P.b i) (P.b j) with hle | hle
  · obtain ⟨x, hx, hgt⟩ := P.irredundant j
    have hxi := hx i hne
    rw [hij] at hxi
    linarith
  · obtain ⟨x, hx, hgt⟩ := P.irredundant i
    have hxj := hx j (Ne.symm hne)
    rw [← hij] at hxj
    linarith

lemma IrredundantPolytope.n_ne_neg_of_nonempty_edgeSegment (P : IrredundantPolytope)
    {i j : Fin P.M} (hne : (P.edgeSegment i j).Nonempty) :
    P.n i ≠ -P.n j := by
  intro hneg
  rcases hne with ⟨x, _, hxi, hxj⟩
  have h0 : inner ℝ (P.n i) x + inner ℝ (P.n j) x = 0 := by
    rw [hneg, inner_neg_left]; ring
  linarith [P.hb i, P.hb j]

lemma IrredundantPolytope.abs_inner_lt_one_of_nonempty_edgeSegment (P : IrredundantPolytope)
    {i j : Fin P.M} (hij : i ≠ j) (hne : (P.edgeSegment i j).Nonempty) :
    |inner ℝ (P.n i) (P.n j)| < 1 := by
  have h1 : P.n i ≠ P.n j := fun h => hij (P.n_injective h)
  have h2 : P.n i ≠ -P.n j := P.n_ne_neg_of_nonempty_edgeSegment hne
  have hsub : 0 < ‖P.n i - P.n j‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr h1)
  have hadd : 0 < ‖P.n i + P.n j‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
    intro h0; exact h2 (eq_neg_of_add_eq_zero_left h0)
  rw [norm_sub_sq_real, P.hn i, P.hn j] at hsub
  rw [norm_add_sq_real, P.hn i, P.hn j] at hadd
  rw [abs_lt]
  constructor <;> linarith

lemma IrredundantPolytope.dihedralAngle_pos_and_lt_pi (P : IrredundantPolytope)
    {i j : Fin P.M} (hij : i ≠ j) (hne : (P.edgeSegment i j).Nonempty) :
    0 < P.dihedralAngle i j ∧ P.dihedralAngle i j < Real.pi := by
  have habs := P.abs_inner_lt_one_of_nonempty_edgeSegment hij hne
  rw [abs_lt] at habs
  refine ⟨Real.arccos_pos.mpr habs.2, ?_⟩
  refine lt_of_le_of_ne (Real.arccos_le_pi _) fun heq => ?_
  have hcos := congrArg Real.cos heq
  dsimp only [IrredundantPolytope.dihedralAngle] at hcos
  rw [Real.cos_arccos habs.1.le habs.2.le, Real.cos_pi] at hcos
  linarith

private lemma exists_triple_ordered {α : Type*} {s : Finset α} (hs : 3 ≤ s.card)
    {t : α → ℝ} (ht : Set.InjOn t s) :
    ∃ k₁ ∈ s, ∃ k₂ ∈ s, ∃ k₃ ∈ s, k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ t k₁ < t k₃ ∧ t k₃ < t k₂ := by
  have hlt : 2 < s.card := by omega
  rw [Finset.two_lt_card] at hlt
  rcases hlt with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have htab : t a ≠ t b := fun h => hab (ht ha hb h)
  have htac : t a ≠ t c := fun h => hac (ht ha hc h)
  have htbc : t b ≠ t c := fun h => hbc (ht hb hc h)
  rcases lt_or_gt_of_ne htab with h1 | h1
  · rcases lt_or_gt_of_ne htbc with h2 | h2
    · exact ⟨a, ha, c, hc, b, hb, hab, hbc.symm, h1, h2⟩
    · rcases lt_or_gt_of_ne htac with h3 | h3
      · exact ⟨a, ha, b, hb, c, hc, hac, hbc, h3, h2⟩
      · exact ⟨c, hc, b, hb, a, ha, hac.symm, hab.symm, h3, h1⟩
  · rcases lt_or_gt_of_ne htac with h2 | h2
    · exact ⟨b, hb, c, hc, a, ha, hab.symm, hac.symm, h1, h2⟩
    · rcases lt_or_gt_of_ne htbc with h3 | h3
      · exact ⟨b, hb, a, ha, c, hc, hbc, hac, h3, h2⟩
      · exact ⟨c, hc, a, ha, b, hb, hbc.symm, hab, h3, h1⟩

private lemma expand_of_orthonormal_triple {v₀ u₁ u₂ z : R3}
    (hv₀ : ‖v₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h01 : inner ℝ v₀ u₁ = 0) (h02 : inner ℝ v₀ u₂ = 0) (h12 : inner ℝ u₁ u₂ = 0)
    (hz : inner ℝ z v₀ = 0) :
    z = inner ℝ z u₁ • u₁ + inner ℝ z u₂ • u₂ := by
  let f : Fin 3 → R3 := ![v₀, u₁, u₂]
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hv₀, hu₁, hu₂, h01, h02, h12, real_inner_comm]
  have hli : LinearIndependent ℝ f := horth.linearIndependent
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  let r : R3 := z - inner ℝ z u₁ • u₁ - inner ℝ z u₂ • u₂
  have hr_orth : ∀ i : Fin 3, inner ℝ r (f i) = 0 := by
    intro i
    fin_cases i
    · change inner ℝ r v₀ = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hz]
      rw [real_inner_comm v₀ u₁, h01, real_inner_comm v₀ u₂, h02]; ring
    · change inner ℝ r u₁ = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu₁]
      rw [real_inner_comm u₁ u₂, h12]; ring
    · change inner ℝ r u₂ = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hu₂, h12]
      ring
  have hr_mem : r ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨i, rfl⟩; rw [real_inner_comm]; exact hr_orth i
    | zero => exact inner_zero_left r
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hr_mem
  have : z - (inner ℝ z u₁ • u₁ + inner ℝ z u₂ • u₂) = 0 := by
    rw [sub_add_eq_sub_sub]; exact hr_mem
  exact sub_eq_zero.mp this

lemma IrredundantPolytope.span_activeSet_eq_top (P : IrredundantPolytope) {x : R3}
    (_hx : x ∈ P.carrier) (hcard : 3 ≤ (P.activeSet x).card) :
    Submodule.span ℝ (P.n '' (P.activeSet x : Set (Fin P.M))) = ⊤ := by
  by_contra hne
  let S : Submodule ℝ R3 := Submodule.span ℝ (P.n '' (P.activeSet x : Set (Fin P.M)))
  have hSorth : Sᗮ ≠ ⊥ := by
    intro hbot
    apply hne
    have := Submodule.finrank_add_finrank_orthogonal S
    rw [hbot, finrank_bot, add_zero] at this
    exact Submodule.eq_top_of_finrank_eq this
  rw [Submodule.ne_bot_iff] at hSorth
  rcases hSorth with ⟨v, hvS, hv0⟩
  let v₀ : R3 := ‖v‖⁻¹ • v
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  have hv₀_orth : ∀ i ∈ P.activeSet x, inner ℝ (P.n i) v₀ = 0 := by
    intro i hi
    have hmem : P.n i ∈ S := Submodule.subset_span ⟨i, hi, rfl⟩
    have hv_inner : inner ℝ (P.n i) v = 0 := (Submodule.mem_orthogonal S v).mp hvS (P.n i) hmem
    rw [inner_smul_right, hv_inner, mul_zero]
  let x' : R3 := x - inner ℝ v₀ x • v₀
  have hx'_orth : inner ℝ x' v₀ = 0 := by
    simp only [x', inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one, real_inner_comm x v₀, sub_self]
  have hx'_inner : ∀ i ∈ P.activeSet x, inner ℝ (P.n i) x' = P.b i := by
    intro i hi
    simp only [x', inner_sub_right, inner_smul_right, hv₀_orth i hi, mul_zero, sub_zero]
    exact (P.mem_activeSet x i).mp hi
  have hx'_ne : x' ≠ 0 := by
    intro h0
    have hne_s : (P.activeSet x).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne_s with ⟨i₀, hi₀⟩
    have := hx'_inner i₀ hi₀
    rw [h0, inner_zero_right] at this
    linarith [P.hb i₀]
  let u₁ : R3 := ‖x'‖⁻¹ • x'
  have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.mpr hx'_ne
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'_pos.le), inv_mul_cancel₀ hx'_pos.ne']
  have h01 : inner ℝ v₀ u₁ = 0 := by
    rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, hx'_orth, mul_zero]
  let W : Submodule ℝ R3 := Submodule.span ℝ ({v₀, u₁} : Set R3)
  have hWorth : Wᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum
    have hle : Module.finrank ℝ W ≤ 2 := by
      have hcardW : ({v₀, u₁} : Finset R3).card ≤ 2 := Finset.card_le_two
      have hspan_eq : W = Submodule.span ℝ (({v₀, u₁} : Finset R3) : Set R3) := by simp [W]
      rw [hspan_eq]
      exact (finrank_span_le_card _).trans (by simpa using hcardW)
    omega
  rw [Submodule.ne_bot_iff] at hWorth
  rcases hWorth with ⟨w, hwW, hw0⟩
  let u₂ : R3 := ‖w‖⁻¹ • w
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le), inv_mul_cancel₀ hwpos.ne']
  have h02 : inner ℝ v₀ u₂ = 0 := by
    have : inner ℝ v₀ w = 0 :=
      (Submodule.mem_orthogonal W w).mp hwW v₀ (Submodule.subset_span (by simp))
    rw [inner_smul_right, this, mul_zero]
  have h12 : inner ℝ u₁ u₂ = 0 := by
    have : inner ℝ u₁ w = 0 :=
      (Submodule.mem_orthogonal W w).mp hwW u₁ (Submodule.subset_span (by simp))
    rw [inner_smul_right, this, mul_zero]
  let c : Fin P.M → ℝ := fun i => inner ℝ (P.n i) u₁
  let s : Fin P.M → ℝ := fun i => inner ℝ (P.n i) u₂
  let t : Fin P.M → ℝ := fun i => s i / c i
  have hc_pos : ∀ i ∈ P.activeSet x, 0 < c i := by
    intro i hi
    simp only [c, u₁, inner_smul_right, hx'_inner i hi]
    exact mul_pos (inv_pos.mpr hx'_pos) (P.hb i)
  have hexpand : ∀ i ∈ P.activeSet x, P.n i = c i • u₁ + s i • u₂ := fun i hi =>
    expand_of_orthonormal_triple hv₀_norm hu₁_norm hu₂_norm h01 h02 h12 (hv₀_orth i hi)
  have ht_inj : Set.InjOn t (P.activeSet x) := by
    intro i hi j hj htij
    have hci : 0 < c i := hc_pos i hi
    have hcj : 0 < c j := hc_pos j hj
    have hsj : s j = (c j / c i) * s i := by
      have : s i / c i = s j / c j := htij
      field_simp [hci.ne', hcj.ne'] at this ⊢
      linarith
    have hnj : P.n j = (c j / c i) • P.n i := by
      rw [hexpand j hj, hexpand i hi]
      have hmul : c j / c i * c i = c j := div_mul_cancel₀ _ hci.ne'
      calc c j • u₁ + s j • u₂
          = (c j / c i * c i) • u₁ + (c j / c i * s i) • u₂ := by rw [hmul, hsj]
        _ = (c j / c i) • (c i • u₁ + s i • u₂) := by module
    have hnorm := congrArg norm hnj
    rw [P.hn j, norm_smul, P.hn i, mul_one,
      Real.norm_of_nonneg (div_nonneg hcj.le hci.le)] at hnorm
    rw [← hnorm, one_smul] at hnj
    exact P.n_injective hnj.symm
  obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h13, h23, ht13, ht32⟩ :=
    exists_triple_ordered hcard ht_inj
  have h12t : 0 < t k₂ - t k₁ := by linarith
  have hc1 : 0 < c k₁ := hc_pos k₁ hk₁
  have hc2 : 0 < c k₂ := hc_pos k₂ hk₂
  have hc3 : 0 < c k₃ := hc_pos k₃ hk₃
  let α₁ : ℝ := c k₃ * (t k₂ - t k₃) / (c k₁ * (t k₂ - t k₁))
  let α₂ : ℝ := c k₃ * (t k₃ - t k₁) / (c k₂ * (t k₂ - t k₁))
  have hα₁ : 0 < α₁ := div_pos (mul_pos hc3 (by linarith)) (mul_pos hc1 h12t)
  have hα₂ : 0 < α₂ := div_pos (mul_pos hc3 (by linarith)) (mul_pos hc2 h12t)
  have hn_comb : P.n k₃ = α₁ • P.n k₁ + α₂ • P.n k₂ := by
    have hcoef1 : α₁ * c k₁ + α₂ * c k₂ = c k₃ := by
      simp only [α₁, α₂]; field_simp [hc1.ne', hc2.ne', h12t.ne']; ring
    have hcoef2 : α₁ * s k₁ + α₂ * s k₂ = s k₃ := by
      have hs1 : s k₁ = c k₁ * t k₁ := by simp only [t]; field_simp [hc1.ne']
      have hs2 : s k₂ = c k₂ * t k₂ := by simp only [t]; field_simp [hc2.ne']
      have hs3 : s k₃ = c k₃ * t k₃ := by simp only [t]; field_simp [hc3.ne']
      rw [hs1, hs2, hs3]
      simp only [α₁, α₂]
      field_simp [hc1.ne', hc2.ne', h12t.ne']
      ring
    rw [hexpand k₃ hk₃, hexpand k₁ hk₁, hexpand k₂ hk₂]
    calc c k₃ • u₁ + s k₃ • u₂
        = (α₁ * c k₁ + α₂ * c k₂) • u₁ + (α₁ * s k₁ + α₂ * s k₂) • u₂ := by rw [hcoef1, hcoef2]
      _ = α₁ • (c k₁ • u₁ + s k₁ • u₂) + α₂ • (c k₂ • u₁ + s k₂ • u₂) := by module
  have hb_comb : P.b k₃ = α₁ * P.b k₁ + α₂ * P.b k₂ := by
    have h := congrArg (fun z : R3 => inner ℝ z x) hn_comb
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at h
    rw [(P.mem_activeSet x k₃).mp hk₃, (P.mem_activeSet x k₁).mp hk₁,
      (P.mem_activeSet x k₂).mp hk₂] at h
    exact h
  obtain ⟨y, hy, hygt⟩ := P.irredundant k₃
  have hy1 := hy k₁ h13
  have hy2 := hy k₂ h23
  have hy3 : inner ℝ (P.n k₃) y = α₁ * inner ℝ (P.n k₁) y + α₂ * inner ℝ (P.n k₂) y := by
    rw [hn_comb, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  have hle : α₁ * inner ℝ (P.n k₁) y + α₂ * inner ℝ (P.n k₂) y ≤ α₁ * P.b k₁ + α₂ * P.b k₂ :=
    add_le_add (mul_le_mul_of_nonneg_left hy1 hα₁.le) (mul_le_mul_of_nonneg_left hy2 hα₂.le)
  linarith

lemma IrredundantPolytope.vertices_finite (P : IrredundantPolytope) : P.vertices.Finite := by
  have hinj : Set.InjOn P.activeSet P.vertices := by
    intro x hx y hy hxy
    have hspan := P.span_activeSet_eq_top hx.1 hx.2
    have horth : x - y ∈ (Submodule.span ℝ (P.n '' (P.activeSet x : Set (Fin P.M))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, hi, rfl⟩
        have hxi := (P.mem_activeSet x i).mp hi
        have hyi := (P.mem_activeSet y i).mp (hxy ▸ hi)
        rw [inner_sub_right, hxi, hyi, sub_self]
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

open scoped Classical in
def IrredundantPolytope.edgeFinset (P : IrredundantPolytope) :
    Finset (Fin P.M × Fin P.M) :=
  Finset.univ.filter (fun e => P.IsEdge e.1 e.2)

lemma IrredundantPolytope.mem_edgeFinset (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) :
    e ∈ P.edgeFinset ↔ P.IsEdge e.1 e.2 := by
  simp [IrredundantPolytope.edgeFinset]

open scoped Classical in
def IrredundantPolytope.edgeP (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) : R3 :=
  if h : P.IsEdge e.1 e.2 then Classical.choose h.2 else 0

open scoped Classical in
def IrredundantPolytope.edgeQ (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) : R3 :=
  if h : P.IsEdge e.1 e.2 then Classical.choose (Classical.choose_spec h.2) else 0

lemma IrredundantPolytope.edgeP_ne_edgeQ (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) : P.edgeP e ≠ P.edgeQ e := by
  have h : P.IsEdge e.1 e.2 := (P.mem_edgeFinset e).mp he
  simp only [IrredundantPolytope.edgeP, IrredundantPolytope.edgeQ, dite_eq_left h]
  exact (Classical.choose_spec (Classical.choose_spec h.2)).1

lemma IrredundantPolytope.edgeSegment_eq_segment (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) :
    P.edgeSegment e.1 e.2 = segment ℝ (P.edgeP e) (P.edgeQ e) := by
  have h : P.IsEdge e.1 e.2 := (P.mem_edgeFinset e).mp he
  simp only [IrredundantPolytope.edgeP, IrredundantPolytope.edgeQ, dite_eq_left h]
  exact (Classical.choose_spec (Classical.choose_spec h.2)).2

lemma IrredundantPolytope.edgeP_mem_edgeSegment (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) : P.edgeP e ∈ P.edgeSegment e.1 e.2 := by
  rw [P.edgeSegment_eq_segment he]; exact left_mem_segment ℝ _ _

lemma IrredundantPolytope.edgeQ_mem_edgeSegment (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) : P.edgeQ e ∈ P.edgeSegment e.1 e.2 := by
  rw [P.edgeSegment_eq_segment he]; exact right_mem_segment ℝ _ _

lemma IrredundantPolytope.inner_n_edgeQ_sub_edgeP (P : IrredundantPolytope) {e : Fin P.M × Fin P.M}
    (he : e ∈ P.edgeFinset) :
    inner ℝ (P.n e.1) (P.edgeQ e - P.edgeP e) = 0 ∧
      inner ℝ (P.n e.2) (P.edgeQ e - P.edgeP e) = 0 := by
  have hp := (P.edgeP_mem_edgeSegment he).2
  have hq := (P.edgeQ_mem_edgeSegment he).2
  constructor <;> rw [inner_sub_right] <;> linarith [hp.1, hp.2, hq.1, hq.2]

lemma IrredundantPolytope.activeSet_eq_pair_of_mem_openSegment (P : IrredundantPolytope)
    {e : Fin P.M × Fin P.M} (he : e ∈ P.edgeFinset)
    {z : R3} (hz : z ∈ openSegment ℝ (P.edgeP e) (P.edgeQ e)) :
    P.activeSet z = {e.1, e.2} := by
  have hz_seg : z ∈ P.edgeSegment e.1 e.2 := by
    rw [P.edgeSegment_eq_segment he]; exact openSegment_subset_segment ℝ _ _ hz
  ext k
  rw [P.mem_activeSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    by_contra hnot
    push Not at hnot
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hp_le := (P.edgeP_mem_edgeSegment he).1 k
    have hq_le := (P.edgeQ_mem_edgeSegment he).1 k
    rw [inner_add_right, inner_smul_right, inner_smul_right] at hk
    have hpk : inner ℝ (P.n k) (P.edgeP e) = P.b k := by
      refine le_antisymm hp_le ?_
      by_contra hlt
      push Not at hlt
      have h1 : a * inner ℝ (P.n k) (P.edgeP e) < a * P.b k := mul_lt_mul_of_pos_left hlt ha
      have h2 : b * inner ℝ (P.n k) (P.edgeQ e) ≤ b * P.b k := mul_le_mul_of_nonneg_left hq_le hb.le
      linarith [show (a + b) * P.b k = P.b k by rw [hab, one_mul]]
    have hqk : inner ℝ (P.n k) (P.edgeQ e) = P.b k := by
      refine le_antisymm hq_le ?_
      by_contra hlt
      push Not at hlt
      have h1 : a * inner ℝ (P.n k) (P.edgeP e) ≤ a * P.b k := mul_le_mul_of_nonneg_left hp_le ha.le
      have h2 : b * inner ℝ (P.n k) (P.edgeQ e) < b * P.b k := mul_lt_mul_of_pos_left hlt hb
      linarith [show (a + b) * P.b k = P.b k by rw [hab, one_mul]]
    have hsub : openSegment ℝ (P.edgeP e) (P.edgeQ e) ⊆ P.vertices := by
      intro w hw
      have hw_seg : w ∈ P.edgeSegment e.1 e.2 := by
        rw [P.edgeSegment_eq_segment he]; exact openSegment_subset_segment ℝ _ _ hw
      refine ⟨hw_seg.1, ?_⟩
      have hsub3 : ({e.1, e.2, k} : Finset (Fin P.M)) ⊆ P.activeSet w := by
        intro m hm
        rw [P.mem_activeSet]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hw_seg.2.1
        · exact hw_seg.2.2
        · rcases hw with ⟨a', b', _, _, hab', rfl⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right, hpk, hqk]
          calc a' * P.b m + b' * P.b m = (a' + b') * P.b m := by ring
            _ = P.b m := by rw [hab', one_mul]
      have hlt : e.1 < e.2 := ((P.mem_edgeFinset e).mp he).1
      have hcard3 : ({e.1, e.2, k} : Finset (Fin P.M)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hnot.2]
        · simp [ne_of_lt hlt, Ne.symm hnot.1]
      exact hcard3 ▸ Finset.card_le_card hsub3
    have hfin : (openSegment ℝ (P.edgeP e) (P.edgeQ e)).Finite :=
      P.vertices_finite.subset hsub
    have hne := P.edgeP_ne_edgeQ he
    have hinj : Function.Injective (fun t : ℝ => (1 - t) • P.edgeP e + t • P.edgeQ e) := by
      intro t₁ t₂ ht
      have hsub0 : (t₁ - t₂) • (P.edgeQ e - P.edgeP e) = 0 := by
        have := sub_eq_zero.mpr ht
        calc (t₁ - t₂) • (P.edgeQ e - P.edgeP e)
            = ((1 - t₁) • P.edgeP e + t₁ • P.edgeQ e) -
                ((1 - t₂) • P.edgeP e + t₂ • P.edgeQ e) := by module
          _ = 0 := this
      rcases smul_eq_zero.mp hsub0 with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.mp h0).symm hne
    have himg : (fun t : ℝ => (1 - t) • P.edgeP e + t • P.edgeQ e) '' Set.Ioo 0 1 ⊆
        openSegment ℝ (P.edgeP e) (P.edgeQ e) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
    have hinf : ((fun t : ℝ => (1 - t) • P.edgeP e + t • P.edgeQ e) '' Set.Ioo 0 1).Infinite :=
      (Set.Ioo_infinite zero_lt_one).image hinj.injOn
    exact hinf (hfin.subset himg)
  · rintro (rfl | rfl)
    · exact hz_seg.2.1
    · exact hz_seg.2.2

lemma IrredundantPolytope.openSegment_disjoint (P : IrredundantPolytope)
    {e₁ e₂ : Fin P.M × Fin P.M} (he₁ : e₁ ∈ P.edgeFinset) (he₂ : e₂ ∈ P.edgeFinset)
    (hne : e₁ ≠ e₂) :
    Disjoint (openSegment ℝ (P.edgeP e₁) (P.edgeQ e₁))
      (openSegment ℝ (P.edgeP e₂) (P.edgeQ e₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have h1 := P.activeSet_eq_pair_of_mem_openSegment he₁ hz₁
  have h2 := P.activeSet_eq_pair_of_mem_openSegment he₂ hz₂
  have heq : ({e₁.1, e₁.2} : Finset (Fin P.M)) = {e₂.1, e₂.2} := h1.symm.trans h2
  have hlt₁ : e₁.1 < e₁.2 := ((P.mem_edgeFinset e₁).mp he₁).1
  have hlt₂ : e₂.1 < e₂.2 := ((P.mem_edgeFinset e₂).mp he₂).1
  have hmem₁ : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin P.M)) := heq ▸ by simp
  have hmem₂ : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin P.M)) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
  have hpair : e₁ = e₂ := by
    apply Prod.ext
    · rcases hmem₁ with h | h
      · exact h
      · rcases hmem₂ with h' | h' <;> omega
    · rcases hmem₂ with h | h
      · rcases hmem₁ with h' | h' <;> omega
      · exact h
  exact hne hpair

private lemma openSegment_eq_of_segment_eq {p q p' q' : R3} (hpq : p ≠ q)
    (hseg : segment ℝ p q = segment ℝ p' q') :
    openSegment ℝ p q = openSegment ℝ p' q' := by
  have hp_in : p' ∈ segment ℝ p q := hseg ▸ left_mem_segment ℝ _ _
  have hq_in : q' ∈ segment ℝ p q := hseg ▸ right_mem_segment ℝ _ _
  have hp'_in : p ∈ segment ℝ p' q' := hseg.symm ▸ left_mem_segment ℝ _ _
  have hq'_in : q ∈ segment ℝ p' q' := hseg.symm ▸ right_mem_segment ℝ _ _
  rcases hp_in with ⟨a₁, b₁, ha₁, hb₁, hab₁, hP_eq⟩
  rcases hq_in with ⟨a₂, b₂, ha₂, hb₂, hab₂, hQ_eq⟩
  rcases hp'_in with ⟨c₁, d₁, hc₁, hd₁, hcd₁, hp_eq⟩
  rcases hq'_in with ⟨c₂, d₂, hc₂, hd₂, hcd₂, hq_eq⟩
  have hsub_ne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hcomb_p : (c₁ * b₁ + d₁ * b₂) • (q - p) = 0 := by
    have h0 : c₁ • (a₁ • p + b₁ • q) + d₁ • (a₂ • p + b₂ • q) = p := by
      rw [hP_eq, hQ_eq]; exact hp_eq
    have hcoeff : c₁ * a₁ + d₁ * a₂ - 1 = -(c₁ * b₁ + d₁ * b₂) := by
      linear_combination c₁ * hab₁ + d₁ * hab₂ + hcd₁
    calc (c₁ * b₁ + d₁ * b₂) • (q - p)
        = (-(c₁ * b₁ + d₁ * b₂)) • p + (c₁ * b₁ + d₁ * b₂) • q := by module
      _ = (c₁ * a₁ + d₁ * a₂ - 1) • p + (c₁ * b₁ + d₁ * b₂) • q := by rw [hcoeff]
      _ = (c₁ • (a₁ • p + b₁ • q) + d₁ • (a₂ • p + b₂ • q)) - p := by module
      _ = 0 := sub_eq_zero.mpr h0
  have hcomb_q : (c₂ * a₁ + d₂ * a₂) • (p - q) = 0 := by
    have h0 : c₂ • (a₁ • p + b₁ • q) + d₂ • (a₂ • p + b₂ • q) = q := by
      rw [hP_eq, hQ_eq]; exact hq_eq
    have hcoeff : c₂ * b₁ + d₂ * b₂ - 1 = -(c₂ * a₁ + d₂ * a₂) := by
      linear_combination c₂ * hab₁ + d₂ * hab₂ + hcd₂
    calc (c₂ * a₁ + d₂ * a₂) • (p - q)
        = (c₂ * a₁ + d₂ * a₂) • p + (-(c₂ * a₁ + d₂ * a₂)) • q := by module
      _ = (c₂ * a₁ + d₂ * a₂) • p + (c₂ * b₁ + d₂ * b₂ - 1) • q := by rw [hcoeff]
      _ = (c₂ • (a₁ • p + b₁ • q) + d₂ • (a₂ • p + b₂ • q)) - q := by module
      _ = 0 := sub_eq_zero.mpr h0
  have hzero1 : c₁ * b₁ + d₁ * b₂ = 0 := (smul_eq_zero.mp hcomb_p).resolve_right hsub_ne
  have hzero2 : c₂ * a₁ + d₂ * a₂ = 0 :=
    (smul_eq_zero.mp hcomb_q).resolve_right (sub_ne_zero.mpr hpq)
  have hcb1 : c₁ * b₁ = 0 := by linarith [mul_nonneg hc₁ hb₁, mul_nonneg hd₁ hb₂]
  have hdb2 : d₁ * b₂ = 0 := by linarith [mul_nonneg hc₁ hb₁, mul_nonneg hd₁ hb₂]
  have hca1 : c₂ * a₁ = 0 := by linarith [mul_nonneg hc₂ ha₁, mul_nonneg hd₂ ha₂]
  have hda2 : d₂ * a₂ = 0 := by linarith [mul_nonneg hc₂ ha₁, mul_nonneg hd₂ ha₂]
  have hb_or : b₁ = 0 ∨ b₂ = 0 := by
    rcases mul_eq_zero.mp hcb1 with hc | hb
    · right; exact (mul_eq_zero.mp hdb2).resolve_left (by linarith)
    · left; exact hb
  have ha_or : a₁ = 0 ∨ a₂ = 0 := by
    rcases mul_eq_zero.mp hca1 with hc | ha
    · right; exact (mul_eq_zero.mp hda2).resolve_left (by linarith)
    · left; exact ha
  rcases hb_or with hb1 | hb2 <;> rcases ha_or with ha1 | ha2
  · linarith
  · have ha1' : a₁ = 1 := by linarith
    have hb2' : b₂ = 1 := by linarith
    rw [ha1', hb1, one_smul, zero_smul, add_zero] at hP_eq
    rw [ha2, hb2', zero_smul, one_smul, zero_add] at hQ_eq
    rw [hP_eq, hQ_eq]
  · have hb1' : b₁ = 1 := by linarith
    have ha2' : a₂ = 1 := by linarith
    rw [ha1, hb1', zero_smul, one_smul, zero_add] at hP_eq
    rw [ha2', hb2, one_smul, zero_smul, add_zero] at hQ_eq
    rw [← hP_eq, ← hQ_eq, openSegment_symm]
  · linarith

private lemma IrredundantPolytope.exists_edge_line_dir (P : IrredundantPolytope)
    {x : R3} {i j : Fin P.M} (hij : i < j) (hx_edge : x ∈ P.edgeSegment i j) :
    ∃ d : R3, d ≠ 0 ∧ inner ℝ (P.n i) d = 0 ∧ inner ℝ (P.n j) d = 0 ∧
      ∀ y ∈ P.edgeSegment i j, ∃ t : ℝ, y = x + t • d := by
  have hxi : inner ℝ (P.n i) x = P.b i := hx_edge.2.1
  have hxj : inner ℝ (P.n j) x = P.b j := hx_edge.2.2
  let W : Submodule ℝ R3 := Submodule.span ℝ ({P.n i, P.n j} : Set R3)
  have hWorth : Wᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum
    have hle : Module.finrank ℝ W ≤ 2 := by
      have hspan_eq : W = Submodule.span ℝ (({P.n i, P.n j} : Finset R3) : Set R3) := by simp [W]
      rw [hspan_eq]
      exact (finrank_span_le_card _).trans (by simpa using Finset.card_le_two)
    omega
  rw [Submodule.ne_bot_iff] at hWorth
  rcases hWorth with ⟨d, hdW, hd0⟩
  have hdi : inner ℝ (P.n i) d = 0 :=
    (Submodule.mem_orthogonal W d).mp hdW (P.n i) (Submodule.subset_span (by simp))
  have hdj : inner ℝ (P.n j) d = 0 :=
    (Submodule.mem_orthogonal W d).mp hdW (P.n j) (Submodule.subset_span (by simp))
  have hli : LinearIndependent ℝ ![P.n i, P.n j] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have habs := P.abs_inner_lt_one_of_nonempty_edgeSegment (ne_of_lt hij) ⟨x, hx_edge⟩
    have hsum : g 0 • P.n i + g 1 • P.n j = 0 := by simpa [Fin.sum_univ_two] using hg
    have h0 := congrArg (fun v => inner ℝ (P.n i) v) hsum
    have h1 := congrArg (fun v => inner ℝ (P.n j) v) hsum
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, P.hn i, P.hn j, one_pow, mul_one] at h0 h1
    rw [real_inner_comm (P.n i) (P.n j)] at h1
    have hsq : inner ℝ (P.n i) (P.n j) ^ 2 < 1 := by nlinarith [abs_lt.mp habs]
    have hprod : g 0 * (1 - inner ℝ (P.n i) (P.n j) ^ 2) = 0 := by
      linear_combination h0 - inner ℝ (P.n i) (P.n j) * h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith)
    have hg1 : g 1 = 0 := by rw [hg0, zero_mul, zero_add] at h1; exact h1
    intro k; fin_cases k <;> assumption
  have hWorth_dim : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    have hWdim : Module.finrank ℝ W = 2 := by
      have hrange : Set.range (![P.n i, P.n j] : Fin 2 → R3) = {P.n i, P.n j} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mem_insert_iff, mem_singleton_iff]
        tauto
      change Module.finrank ℝ (Submodule.span ℝ ({P.n i, P.n j} : Set R3)) = 2
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
    rw [hWdim, finrank_euclideanSpace_fin] at hsum
    omega
  have hWorth_eq_span : Wᗮ = Submodule.span ℝ ({d} : Set R3) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hdW
    · rw [finrank_span_singleton hd0, hWorth_dim]
  refine ⟨d, hd0, hdi, hdj, fun y hy => ?_⟩
  have hyx : y - x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [inner_sub_right, hy.2.1, hxi, sub_self]
      · rw [inner_sub_right, hy.2.2, hxj, sub_self]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hWorth_eq_span, Submodule.mem_span_singleton] at hyx
  rcases hyx with ⟨t, ht⟩
  exact ⟨t, eq_add_of_sub_eq' ht.symm⟩

lemma IrredundantPolytope.isEdge_of_activeSet_eq_pair (P : IrredundantPolytope)
    {x : R3} (hx : x ∈ P.carrier) {i j : Fin P.M} (hij : i < j)
    (hact : P.activeSet x = {i, j}) :
    (i, j) ∈ P.edgeFinset ∧ x ∈ openSegment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) := by
  have hxi : inner ℝ (P.n i) x = P.b i := (P.mem_activeSet x i).mp (hact ▸ by simp)
  have hxj : inner ℝ (P.n j) x = P.b j := (P.mem_activeSet x j).mp (hact ▸ by simp)
  obtain ⟨d, hd0, hdi, hdj, hline⟩ := P.exists_edge_line_dir hij ⟨hx, hxi, hxj⟩
  let T : Set ℝ := {t : ℝ | x + t • d ∈ P.carrier}
  have hT_iff : ∀ t : ℝ, t ∈ T ↔ x + t • d ∈ P.edgeSegment i j := by
    intro t
    refine ⟨fun ht => ⟨ht, ?_, ?_⟩, fun ht => ht.1⟩
    · rw [inner_add_right, inner_smul_right, hxi, hdi, mul_zero, add_zero]
    · rw [inner_add_right, inner_smul_right, hxj, hdj, mul_zero, add_zero]
  have hT_closed : IsClosed T :=
    P.compact.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hT_bdd : Bornology.IsBounded T := by
    obtain ⟨R, hR⟩ := P.compact.isBounded.subset_closedBall x
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R / ‖d‖, fun t ht => ?_⟩
    have hnorm : ‖t • d‖ ≤ R := by
      have := hR ht
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_eq_abs] at hnorm
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (le_div_iff₀ (norm_pos_iff.mpr hd0)).mpr hnorm
  have hT_comp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd
  have hT_conv : Convex ℝ T := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have hcomb : x + (a * t₁ + b * t₂) • d = a • (x + t₁ • d) + b • (x + t₂ • d) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hab, one_smul,
        add_smul]
    change x + (a * t₁ + b * t₂) • d ∈ P.carrier
    rw [hcomb]
    exact P.carrier_isConvexBody.2.1 ht₁ ht₂ ha hb hab
  have h0T : (0 : ℝ) ∈ T := by simpa [T] using hx
  have h0_int : ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → t ∈ T := by
    have hstrict : ∀ k : Fin P.M, k ≠ i → k ≠ j → inner ℝ (P.n k) x < P.b k := by
      intro k hki hkj
      refine lt_of_le_of_ne (hx k) fun heq => ?_
      have hmem : k ∈ P.activeSet x := (P.mem_activeSet x k).mpr heq
      rw [hact] at hmem
      simp [hki, hkj] at hmem
    have hopen : ∀ k : Fin P.M, ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ →
        inner ℝ (P.n k) (x + t • d) ≤ P.b k := by
      intro k
      by_cases hki : k = i
      · subst hki; refine ⟨1, one_pos, fun t _ => ?_⟩
        rw [inner_add_right, inner_smul_right, hxi, hdi, mul_zero, add_zero]
      · by_cases hkj : k = j
        · subst hkj; refine ⟨1, one_pos, fun t _ => ?_⟩
          rw [inner_add_right, inner_smul_right, hxj, hdj, mul_zero, add_zero]
        · have hlt := hstrict k hki hkj
          have hpos : 0 < P.b k - inner ℝ (P.n k) x := by linarith
          refine ⟨(P.b k - inner ℝ (P.n k) x) / (‖d‖ + 1),
            div_pos hpos (by positivity), fun t ht => ?_⟩
          rw [inner_add_right, inner_smul_right]
          have hcs : |inner ℝ (P.n k) d| ≤ ‖d‖ := by
            simpa [P.hn k] using abs_real_inner_le_norm (P.n k) d
          have h1 : t * inner ℝ (P.n k) d ≤ |t| * ‖d‖ :=
            (le_abs_self _).trans
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg t))
          have h2 : |t| * ‖d‖ ≤ (P.b k - inner ℝ (P.n k) x) / (‖d‖ + 1) * (‖d‖ + 1) :=
            mul_le_mul ht (by linarith) (norm_nonneg d) (div_nonneg hpos.le (by positivity))
          rw [div_mul_cancel₀ _ (by positivity)] at h2
          linarith
    choose δf hδf_pos hδf using hopen
    have hne_fin : (Finset.univ : Finset (Fin P.M)).Nonempty := ⟨i, Finset.mem_univ i⟩
    let δ := Finset.univ.inf' hne_fin δf
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_fin).mpr fun k _ => hδf_pos k
    exact ⟨δ, hδ_pos, fun t ht k => hδf k t (ht.trans (Finset.inf'_le δf (Finset.mem_univ k)))⟩
  rcases h0_int with ⟨δ, hδ_pos, hδT⟩
  let tMin : ℝ := sInf T
  let tMax : ℝ := sSup T
  have htMin_mem : tMin ∈ T := hT_comp.isClosed.csInf_mem ⟨0, h0T⟩ hT_comp.bddBelow
  have htMax_mem : tMax ∈ T := hT_comp.isClosed.csSup_mem ⟨0, h0T⟩ hT_comp.bddAbove
  have htMin_neg : tMin < 0 := by
    have hle : tMin ≤ -δ := csInf_le hT_comp.bddBelow
      (hδT (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]))
    linarith
  have htMax_pos : 0 < tMax := by
    have hle : δ ≤ tMax := le_csSup hT_comp.bddAbove (hδT δ (by rw [abs_of_pos hδ_pos]))
    linarith
  have hT_eq : T = Set.Icc tMin tMax := by
    ext t
    exact ⟨fun ht => ⟨csInf_le hT_comp.bddBelow ht, le_csSup hT_comp.bddAbove ht⟩,
      fun ht => hT_conv.ordConnected.out htMin_mem htMax_mem ht⟩
  let p := x + tMin • d
  let q := x + tMax • d
  have hpq : p ≠ q := by
    intro h
    have h0 : (tMax - tMin) • d = 0 := by
      have := sub_eq_zero.mpr h.symm
      calc (tMax - tMin) • d = (x + tMax • d) - (x + tMin • d) := by module
        _ = 0 := this
    rcases smul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exact hd0 h1
  have hedge_eq : P.edgeSegment i j = segment ℝ p q := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, rfl⟩ := hline y hy
      have ht : t ∈ Set.Icc tMin tMax := hT_eq ▸ (hT_iff t).mpr hy
      have hlen : 0 < tMax - tMin := by linarith
      refine ⟨(tMax - t) / (tMax - tMin), (t - tMin) / (tMax - tMin),
        div_nonneg (by linarith [ht.2]) hlen.le, div_nonneg (by linarith [ht.1]) hlen.le,
        by field_simp; ring, ?_⟩
      simp only [p, q]
      have h1 : (tMax - t) / (tMax - tMin) + (t - tMin) / (tMax - tMin) = 1 := by
        field_simp; ring
      have h2 : (tMax - t) / (tMax - tMin) * tMin + (t - tMin) / (tMax - tMin) * tMax = t := by
        field_simp; ring
      calc ((tMax - t) / (tMax - tMin)) • (x + tMin • d) +
            ((t - tMin) / (tMax - tMin)) • (x + tMax • d)
          = ((tMax - t) / (tMax - tMin) + (t - tMin) / (tMax - tMin)) • x +
            ((tMax - t) / (tMax - tMin) * tMin + (t - tMin) / (tMax - tMin) * tMax) • d := by
            module
        _ = x + t • d := by rw [h1, h2, one_smul]
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hcomb : a • p + b • q = x + (a * tMin + b * tMax) • d := by
        simp only [p, q]
        calc a • (x + tMin • d) + b • (x + tMax • d)
            = (a + b) • x + (a * tMin + b * tMax) • d := by module
          _ = x + (a * tMin + b * tMax) • d := by rw [hab, one_smul]
      rw [hcomb, ← hT_iff, hT_eq]
      have h1 : tMin ≤ a * tMin + b * tMax := by
        have hlt : tMin ≤ tMax := by linarith
        have hbm : b * tMin ≤ b * tMax := mul_le_mul_of_nonneg_left hlt hb
        calc tMin = (a + b) * tMin := by rw [hab, one_mul]
          _ = a * tMin + b * tMin := by ring
          _ ≤ a * tMin + b * tMax := by linarith
      have h2 : a * tMin + b * tMax ≤ tMax := by
        have hlt : tMin ≤ tMax := by linarith
        have ham : a * tMin ≤ a * tMax := mul_le_mul_of_nonneg_left hlt ha
        calc a * tMin + b * tMax ≤ a * tMax + b * tMax := by linarith
          _ = (a + b) * tMax := by ring
          _ = tMax := by rw [hab, one_mul]
      exact ⟨h1, h2⟩
  have hisEdge : (i, j) ∈ P.edgeFinset := (P.mem_edgeFinset (i, j)).mpr ⟨hij, p, q, hpq, hedge_eq⟩
  refine ⟨hisEdge, ?_⟩
  have hseg_eq : segment ℝ p q = segment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) :=
    hedge_eq.symm.trans (P.edgeSegment_eq_segment hisEdge)
  have hx_open_pq : x ∈ openSegment ℝ p q := by
    have hlen : 0 < tMax - tMin := by linarith
    refine ⟨tMax / (tMax - tMin), (-tMin) / (tMax - tMin),
      div_pos htMax_pos hlen, div_pos (by linarith) hlen, by field_simp; ring, ?_⟩
    simp only [p, q]
    have h1 : tMax / (tMax - tMin) + (-tMin) / (tMax - tMin) = 1 := by field_simp; ring
    have h2 : tMax / (tMax - tMin) * tMin + (-tMin) / (tMax - tMin) * tMax = 0 := by
      field_simp; ring
    calc (tMax / (tMax - tMin)) • (x + tMin • d) + ((-tMin) / (tMax - tMin)) • (x + tMax • d)
        = (tMax / (tMax - tMin) + (-tMin) / (tMax - tMin)) • x +
          (tMax / (tMax - tMin) * tMin + (-tMin) / (tMax - tMin) * tMax) • d := by module
      _ = x := by rw [h1, h2, one_smul, zero_smul, add_zero]
  have hopen_eq : openSegment ℝ p q = openSegment ℝ (P.edgeP (i, j)) (P.edgeQ (i, j)) :=
    openSegment_eq_of_segment_eq hpq hseg_eq
  rwa [← hopen_eq]

end

end Hadwiger3D

end

/- Background · Polytope · GoodDirs -/
section

open Set Metric
open scoped Topology

namespace Hadwiger3D

noncomputable section

lemma piW_image_interior_subset (w : R3) (K : Set R3) :
    piW w '' interior K ⊆ interior (piW w '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx ⊢
  rcases hx with ⟨r, hr, hball⟩
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let y : R3 := x + ((z : R3) - (piW w x : R3))
  have hy : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = (z : R3) - (piW w x : R3) := by simp [y]
    rw [hsub]
    exact hz
  refine ⟨y, hy, ?_⟩
  have hpi_z : piW w (z : R3) = z := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
  have hpi_x : piW w (piW w x : R3) = piW w x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (piW w x)
  simp only [y, map_add, map_sub, hpi_z, hpi_x, add_sub_cancel]

lemma inner_perp_piW (w : R3) (u : Perp w) (y : R3) :
    inner ℝ u (piW w y) = inner ℝ (u : R3) y := by
  change inner ℝ (u : R3) (piW w y : R3) = inner ℝ (u : R3) y
  have horth : y - (piW w y : R3) ∈ (Perp w)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  have h0 : inner ℝ (u : R3) (y - (piW w y : R3)) = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth u.1 u.2
  rw [inner_sub_right] at h0
  linarith

lemma IrredundantPolytope.genDirs_no_parallel_edge (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.genDirs) (i j : Fin P.M) (p q : R3)
    (hedge : P.IsEdge i j) (hseg : P.edgeSegment i j = segment ℝ p q) :
    ¬ ∃ t : ℝ, q - p = t • w.1 := by
  rintro ⟨t, ht⟩
  have hpq : p ≠ q := by
    rcases hedge.2 with ⟨p₀, q₀, hp₀q₀, hseg₀⟩
    intro heq
    subst heq
    have h1 : p₀ ∈ segment ℝ p p := hseg ▸ hseg₀.symm ▸ left_mem_segment ℝ p₀ q₀
    have h2 : q₀ ∈ segment ℝ p p := hseg ▸ hseg₀.symm ▸ right_mem_segment ℝ p₀ q₀
    rw [segment_same, Set.mem_singleton_iff] at h1 h2
    exact hp₀q₀ (h1.trans h2.symm)
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at ht
    exact hpq (sub_eq_zero.mp ht).symm
  have hp : p ∈ P.edgeSegment i j := hseg ▸ left_mem_segment ℝ p q
  have hq : q ∈ P.edgeSegment i j := hseg ▸ right_mem_segment ℝ p q
  have h0 : inner ℝ (P.n i) (q - p) = 0 := by
    rw [inner_sub_right, hq.2.1, hp.2.1, sub_self]
  rw [ht, inner_smul_right] at h0
  exact hw i ((mul_eq_zero.mp h0).resolve_left ht0)

lemma IrredundantPolytope.genDirs_eq_sdiff_greatCircles (P : IrredundantPolytope) :
    P.genDirs = Set.univ \ ⋃ i : Fin P.M, {ξ : S2 | inner ℝ (P.n i) ξ.1 = 0} := by
  ext ξ
  simp [IrredundantPolytope.genDirs]

lemma IrredundantPolytope.genDirs_isOpen (P : IrredundantPolytope) :
    IsOpen P.genDirs := by
  have heq : P.genDirs = ⋂ i : Fin P.M, {w : S2 | inner ℝ (P.n i) w.1 ≠ 0} := by
    ext w; simp [IrredundantPolytope.genDirs]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne.preimage (continuous_const.inner continuous_subtype_val)

lemma IrredundantPolytope.genDirs_compl (P : IrredundantPolytope) :
    P.genDirsᶜ = ⋃ i : Fin P.M, {w : S2 | inner ℝ (P.n i) w.1 = 0} := by
  ext w
  simp [IrredundantPolytope.genDirs]

lemma IrredundantPolytope.genDirs_subset_segmentFreeDirs (P : IrredundantPolytope) :
    P.genDirs ⊆ segmentFreeDirs P.carrier := by
  intro w hw a ha b hb hab hseg ⟨t, ht⟩
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at ht
    exact hab (sub_eq_zero.mp ht).symm
  let z : R3 := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hz_seg : z ∈ segment ℝ a b :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hz_fr : z ∈ frontier P.carrier := hseg hz_seg
  rw [P.mem_frontier_iff] at hz_fr
  rcases hz_fr.2 with ⟨i, hi⟩
  have haP : a ∈ P.carrier := ((P.mem_frontier_iff a).mp ha).1
  have hbP : b ∈ P.carrier := ((P.mem_frontier_iff b).mp hb).1
  simp only [z, inner_add_right, inner_smul_right] at hi
  have hai : inner ℝ (P.n i) a = P.b i := by linarith [haP i, hbP i]
  have hbi : inner ℝ (P.n i) b = P.b i := by linarith [haP i, hbP i]
  have h0 : inner ℝ (P.n i) (b - a) = 0 := by rw [inner_sub_right, hbi, hai, sub_self]
  rw [ht, inner_smul_right] at h0
  exact hw i ((mul_eq_zero.mp h0).resolve_left ht0)

def IrredundantPolytope.shadowEdges (P : IrredundantPolytope) (w : S2) :
    Finset (Fin P.M × Fin P.M) :=
  P.edgeFinset.filter (fun e => inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0)

lemma IrredundantPolytope.mem_shadowEdges (P : IrredundantPolytope) (w : S2)
    (e : Fin P.M × Fin P.M) :
    e ∈ P.shadowEdges w ↔
      e ∈ P.edgeFinset ∧ inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 := by
  simp [IrredundantPolytope.shadowEdges]

lemma IrredundantPolytope.exists_perp_normal_of_shadowEdge (P : IrredundantPolytope) {w : S2}
    {e : Fin P.M × Fin P.M} (he : e ∈ P.shadowEdges w) :
    ∃ nStar : Perp w.1, nStar ≠ 0 ∧
      0 < inner ℝ nStar (piW w.1 (P.edgeP e)) ∧
      (∀ x ∈ P.edgeSegment e.1 e.2,
        inner ℝ nStar (piW w.1 x) = inner ℝ nStar (piW w.1 (P.edgeP e))) ∧
      (∀ y ∈ P.carrier,
        inner ℝ nStar (piW w.1 y) ≤ inner ℝ nStar (piW w.1 (P.edgeP e))) := by
  have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
  have hneg : inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 :=
    ((P.mem_shadowEdges w e).mp he).2
  set s₁ : ℝ := inner ℝ (P.n e.1) w.1
  set s₂ : ℝ := inner ℝ (P.n e.2) w.1
  have hs₁ : s₁ ≠ 0 := fun h => by simp [h] at hneg
  have hs₂ : s₂ ≠ 0 := fun h => by simp [h] at hneg
  have ha : 0 < |s₂| := abs_pos.mpr hs₂
  have hb : 0 < |s₁| := abs_pos.mpr hs₁
  have hcancel : |s₂| * s₁ + |s₁| * s₂ = 0 := by
    rcases lt_or_gt_of_ne hs₁ with h1 | h1
    · have h2 : 0 < s₂ := by nlinarith
      rw [abs_of_pos h2, abs_of_neg h1]; ring
    · have h2 : s₂ < 0 := by nlinarith
      rw [abs_of_neg h2, abs_of_pos h1]; ring
  let v : R3 := |s₂| • P.n e.1 + |s₁| • P.n e.2
  have hv_mem : v ∈ Perp w.1 := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨t, rfl⟩
    rw [real_inner_comm, inner_smul_right]
    have hvw : inner ℝ v w.1 = 0 := by
      simp only [v, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      exact hcancel
    rw [hvw, mul_zero]
  let nStar : Perp w.1 := ⟨v, hv_mem⟩
  have hval : ∀ x ∈ P.edgeSegment e.1 e.2,
      inner ℝ nStar (piW w.1 x) = |s₂| * P.b e.1 + |s₁| * P.b e.2 := by
    intro x hx
    rw [inner_perp_piW]
    simp only [nStar, v, inner_add_left, inner_smul_left, RCLike.conj_to_real, hx.2.1, hx.2.2]
  have hpos : 0 < inner ℝ nStar (piW w.1 (P.edgeP e)) := by
    rw [hval (P.edgeP e) (P.edgeP_mem_edgeSegment he_edge)]
    exact add_pos (mul_pos ha (P.hb e.1)) (mul_pos hb (P.hb e.2))
  have hne0 : nStar ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨nStar, hne0, hpos, ?_, ?_⟩
  · intro x hx
    rw [hval x hx, hval (P.edgeP e) (P.edgeP_mem_edgeSegment he_edge)]
  · intro y hy
    rw [hval (P.edgeP e) (P.edgeP_mem_edgeSegment he_edge), inner_perp_piW]
    simp only [nStar, v, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy e.1) ha.le)
      (mul_le_mul_of_nonneg_left (hy e.2) hb.le)

lemma IrredundantPolytope.edgeSegment_subset_shadowBoundary (P : IrredundantPolytope) {w : S2}
    {e : Fin P.M × Fin P.M} (he : e ∈ P.shadowEdges w) :
    P.edgeSegment e.1 e.2 ⊆ shadowBoundary P.carrier w.1 := by
  obtain ⟨nStar, hne0, _, hconst, hmax⟩ := P.exists_perp_normal_of_shadowEdge he
  intro x hx
  have hx_fr : x ∈ frontier P.carrier := by
    rw [P.mem_frontier_iff]
    exact ⟨hx.1, e.1, hx.2.1⟩
  have hcompD : IsCompact (piW w.1 '' P.carrier) := P.compact.image (piW w.1).continuous
  have hx_proj_fr : piW w.1 x ∈ frontier (projPlane P.carrier w.1) := by
    change piW w.1 x ∈ frontier (piW w.1 '' P.carrier)
    rw [frontier, hcompD.isClosed.closure_eq, Set.mem_sdiff]
    refine ⟨⟨x, hx.1, rfl⟩, fun hint => ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨r, hr, hball⟩
    have hnpos : 0 < ‖nStar‖ := norm_pos_iff.mpr hne0
    let z' : Perp w.1 := piW w.1 x + (r / (2 * ‖nStar‖)) • nStar
    have hz'_mem : z' ∈ piW w.1 '' P.carrier := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - piW w.1 x = (r / (2 * ‖nStar‖)) • nStar := by simp [z']
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (by positivity))]
      have : r / (2 * ‖nStar‖) * ‖nStar‖ = r / 2 := by field_simp
      rw [this]; linarith
    rcases hz'_mem with ⟨y, hyP, hyz⟩
    have hle := hmax y hyP
    rw [hyz, ← hconst x hx] at hle
    simp only [z', inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < r / (2 * ‖nStar‖) * ‖nStar‖ ^ 2 := by positivity
    linarith
  rw [shadowBoundary_eq_frontier_inter_preimage P.carrier_isConvexBody w]
  exact ⟨hx_fr, hx_proj_fr⟩

private lemma IrredundantPolytope.exists_shift_mem_interior (P : IrredundantPolytope)
    {x d : R3} (hx : x ∈ P.carrier) (hd : ∀ i ∈ P.activeSet x, inner ℝ (P.n i) d < 0) :
    ∃ δ : ℝ, 0 < δ ∧ x + δ • d ∈ interior P.carrier := by
  have hper : ∀ i : Fin P.M, ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ →
      inner ℝ (P.n i) (x + t • d) < P.b i := by
    intro i
    by_cases hi : i ∈ P.activeSet x
    · refine ⟨1, one_pos, fun t ht _ => ?_⟩
      rw [inner_add_right, inner_smul_right, (P.mem_activeSet x i).mp hi]
      have hneg := hd i hi
      nlinarith
    · have hlt : inner ℝ (P.n i) x < P.b i :=
        lt_of_le_of_ne (hx i) (fun h => hi ((P.mem_activeSet x i).mpr h))
      have hpos : 0 < P.b i - inner ℝ (P.n i) x := by linarith
      refine ⟨(P.b i - inner ℝ (P.n i) x) / (2 * (‖d‖ + 1)), div_pos hpos (by positivity),
        fun t ht htle => ?_⟩
      rw [inner_add_right, inner_smul_right]
      have hcs : inner ℝ (P.n i) d ≤ ‖d‖ :=
        (le_abs_self _).trans (by simpa [P.hn i] using abs_real_inner_le_norm (P.n i) d)
      have h1 : t * inner ℝ (P.n i) d ≤ t * (‖d‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      have h2 : t * (‖d‖ + 1) ≤ (P.b i - inner ℝ (P.n i) x) / 2 := by
        calc t * (‖d‖ + 1) ≤ (P.b i - inner ℝ (P.n i) x) / (2 * (‖d‖ + 1)) * (‖d‖ + 1) :=
              mul_le_mul_of_nonneg_right htle (by positivity)
          _ = (P.b i - inner ℝ (P.n i) x) / 2 := by field_simp
      linarith
  choose δf hδf_pos hδf using hper
  have hMpos : 0 < P.M := by have := P.hM; omega
  have hne : (Finset.univ : Finset (Fin P.M)).Nonempty := ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
  let δ := Finset.univ.inf' hne δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ => hδf_pos i
  refine ⟨δ, hδ_pos, ?_⟩
  rw [P.mem_interior_iff]
  intro i
  exact hδf i δ hδ_pos (Finset.inf'_le δf (Finset.mem_univ i))

lemma IrredundantPolytope.shadowBoundary_subset_vertices_union_shadowEdges
    (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.genDirs) :
    shadowBoundary P.carrier w.1 ⊆
      P.vertices ∪ ⋃ e ∈ P.shadowEdges w, openSegment ℝ (P.edgeP e) (P.edgeQ e) := by
  intro x hx
  rw [shadowBoundary_eq_frontier_inter_preimage P.carrier_isConvexBody w] at hx
  have hx_fr : x ∈ frontier P.carrier := hx.1
  have hx_proj_fr : piW w.1 x ∈ frontier (piW w.1 '' P.carrier) := hx.2
  have hx_P : x ∈ P.carrier := ((P.mem_frontier_iff x).mp hx_fr).1
  by_cases h3 : 3 ≤ (P.activeSet x).card
  · exact Or.inl ⟨hx_P, h3⟩
  · right
    have h1 : 1 ≤ (P.activeSet x).card := by
      rcases ((P.mem_frontier_iff x).mp hx_fr).2 with ⟨i, hi⟩
      exact Finset.card_pos.mpr ⟨i, (P.mem_activeSet x i).mpr hi⟩
    have hcard : (P.activeSet x).card = 1 ∨ (P.activeSet x).card = 2 := by omega
    rcases hcard with hc1 | hc2
    · exfalso
      rcases Finset.card_eq_one.mp hc1 with ⟨i, hi_eq⟩
      have hne0 : inner ℝ (P.n i) w.1 ≠ 0 := hw i
      let s : ℝ := if 0 < inner ℝ (P.n i) w.1 then -1 else 1
      have hneg : inner ℝ (P.n i) (s • w.1) < 0 := by
        rw [inner_smul_right]
        by_cases hpos : 0 < inner ℝ (P.n i) w.1
        · simp [s, hpos]
        · simp only [s, ite_eq_right hpos, one_mul]
          exact lt_of_le_of_ne (not_lt.mp hpos) hne0
      obtain ⟨δ, _, hint⟩ := P.exists_shift_mem_interior hx_P (d := s • w.1) (fun k hk => by
        rw [hi_eq, Finset.mem_singleton] at hk; subst hk; exact hneg)
      have hpi : piW w.1 (x + δ • (s • w.1)) = piW w.1 x := by
        rw [map_add, map_smul, map_smul, piW_self, smul_zero, smul_zero, add_zero]
      have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
        hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
      exact hx_proj_fr.2 hmem_int
    · rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hab_eq⟩
      have hor : (a < b ∧ P.activeSet x = {a, b}) ∨ (b < a ∧ P.activeSet x = {b, a}) := by
        rcases lt_or_gt_of_ne hab with h | h
        · exact Or.inl ⟨h, hab_eq⟩
        · exact Or.inr ⟨h, by rw [hab_eq, Finset.pair_comm]⟩
      obtain ⟨i, j, hij, hact⟩ : ∃ i j : Fin P.M, i < j ∧ P.activeSet x = {i, j} := by
        rcases hor with ⟨h, heq⟩ | ⟨h, heq⟩
        · exact ⟨a, b, h, heq⟩
        · exact ⟨b, a, h, heq⟩
      have hneg : inner ℝ (P.n i) w.1 * inner ℝ (P.n j) w.1 < 0 := by
        by_contra hnot
        push Not at hnot
        have hi0 : inner ℝ (P.n i) w.1 ≠ 0 := hw i
        have hj0 : inner ℝ (P.n j) w.1 ≠ 0 := hw j
        let s : ℝ := if 0 < inner ℝ (P.n i) w.1 then -1 else 1
        have hlt_i : inner ℝ (P.n i) (s • w.1) < 0 := by
          rw [inner_smul_right]
          by_cases hpos : 0 < inner ℝ (P.n i) w.1
          · simp [s, hpos]
          · simp only [s, ite_eq_right hpos, one_mul]
            exact lt_of_le_of_ne (not_lt.mp hpos) hi0
        have hlt_j : inner ℝ (P.n j) (s • w.1) < 0 := by
          rw [inner_smul_right]
          by_cases hpos : 0 < inner ℝ (P.n i) w.1
          · simp only [s, ite_eq_left hpos, neg_one_mul, Left.neg_neg_iff]
            have hge : 0 ≤ inner ℝ (P.n j) w.1 := nonneg_of_mul_nonneg_right hnot hpos
            exact lt_of_le_of_ne hge hj0.symm
          · simp only [s, ite_eq_right hpos, one_mul]
            have hlt0 : inner ℝ (P.n i) w.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi0
            have hle : inner ℝ (P.n j) w.1 ≤ 0 := nonpos_of_mul_nonneg_right hnot hlt0
            exact lt_of_le_of_ne hle hj0
        obtain ⟨δ, _, hint⟩ := P.exists_shift_mem_interior hx_P (d := s • w.1) (fun k hk => by
          rw [hact, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption)
        have hpi : piW w.1 (x + δ • (s • w.1)) = piW w.1 x := by
          rw [map_add, map_smul, map_smul, piW_self, smul_zero, smul_zero, add_zero]
        have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
          hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
        exact hx_proj_fr.2 hmem_int
      obtain ⟨hedge, hopen⟩ := P.isEdge_of_activeSet_eq_pair hx_P hij hact
      refine mem_biUnion ?_ hopen
      exact (P.mem_shadowEdges w (i, j)).mpr ⟨hedge, hneg⟩

lemma IrredundantPolytope.piW_edgeP_ne_edgeQ (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.genDirs) {e : Fin P.M × Fin P.M} (he : e ∈ P.edgeFinset) :
    piW w.1 (P.edgeP e) ≠ piW w.1 (P.edgeQ e) := by
  intro heq
  have h0 : piW w.1 (P.edgeQ e - P.edgeP e) = 0 := by rw [map_sub, heq, sub_self]
  rw [piW, Submodule.orthogonalProjectionOnto_eq_zero_iff] at h0
  have hmem : P.edgeQ e - P.edgeP e ∈ Submodule.span ℝ ({w.1} : Set R3) := by
    have hclosed : (Submodule.span ℝ ({w.1} : Set R3))ᗮᗮ = Submodule.span ℝ ({w.1} : Set R3) :=
      Submodule.orthogonal_orthogonal _
    rwa [← hclosed]
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨t, ht⟩
  exact P.genDirs_no_parallel_edge hw e.1 e.2 (P.edgeP e) (P.edgeQ e)
    ((P.mem_edgeFinset e).mp he) (P.edgeSegment_eq_segment he) ⟨t, ht.symm⟩

lemma IrredundantPolytope.piW_edge_linIndep (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.genDirs) {e : Fin P.M × Fin P.M} (he : e ∈ P.shadowEdges w) :
    ∀ a b : ℝ, a • piW w.1 (P.edgeP e) + b • piW w.1 (P.edgeQ e) = 0 → a = 0 ∧ b = 0 := by
  have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
  obtain ⟨nStar, _, hpos, hconst, _⟩ := P.exists_perp_normal_of_shadowEdge he
  have hq_eq : inner ℝ nStar (piW w.1 (P.edgeQ e)) = inner ℝ nStar (piW w.1 (P.edgeP e)) :=
    hconst (P.edgeQ e) (P.edgeQ_mem_edgeSegment he_edge)
  intro a b hab
  have h0 := congrArg (fun z : Perp w.1 => inner ℝ nStar z) hab
  simp only [inner_add_right, inner_smul_right, inner_zero_right, hq_eq] at h0
  have hab0 : a + b = 0 := by
    have : (a + b) * inner ℝ nStar (piW w.1 (P.edgeP e)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hpos.ne'
  have hb : b = -a := by linarith
  rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hab
  have hsub_ne : piW w.1 (P.edgeP e) - piW w.1 (P.edgeQ e) ≠ 0 :=
    sub_ne_zero.mpr (P.piW_edgeP_ne_edgeQ hw he_edge)
  have ha0 : a = 0 := (smul_eq_zero.mp hab).resolve_right hsub_ne
  exact ⟨ha0, by linarith⟩

end

end Hadwiger3D

end

/- Background · Polytope · Planar2D -/
section

open Set Metric
open scoped Topology Pointwise

namespace Hadwiger3D

noncomputable section

lemma polytope_convex_smul_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hDconv : Convex ℝ D) (h0 : (0 : E) ∈ interior D)
    {y : E} (hy : y ∈ D) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r • y ∈ interior D := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0 ⊢
  rcases h0 with ⟨δ, hδ, hball⟩
  refine ⟨(1 - r) * δ, mul_pos (by linarith) hδ, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1r : 0 < 1 - r := by linarith
  have hw : (1 - r)⁻¹ • (z - r • y) ∈ D := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1r.le)]
    calc (1 - r)⁻¹ * ‖z - r • y‖ < (1 - r)⁻¹ * ((1 - r) * δ) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr h1r)
      _ = δ := by field_simp
  have hcomb := hDconv hy hw hr0 h1r.le (by ring)
  have heq : r • y + (1 - r) • ((1 - r)⁻¹ • (z - r • y)) = z := by
    rw [smul_smul, mul_inv_cancel₀ h1r.ne', one_smul, add_sub_cancel]
  rwa [heq] at hcomb

lemma IrredundantPolytope.piW_injOn_shadowBoundary (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.genDirs) :
    Set.InjOn (piW w.1) (shadowBoundary P.carrier w.1) := by
  intro x hx y hy hxy
  rw [shadowBoundary_eq_frontier_inter_preimage P.carrier_isConvexBody w] at hx hy
  by_contra hne
  have h0 : piW w.1 (y - x) = 0 := by rw [map_sub, hxy, sub_self]
  rw [piW, Submodule.orthogonalProjectionOnto_eq_zero_iff] at h0
  have hmem : y - x ∈ Submodule.span ℝ ({w.1} : Set R3) := by
    have hcl : (Submodule.span ℝ ({w.1} : Set R3))ᗮᗮ = Submodule.span ℝ ({w.1} : Set R3) :=
      Submodule.orthogonal_orthogonal _
    rwa [← hcl]
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨t, ht⟩
  have hseg : segment ℝ x y ⊆ frontier P.carrier := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hxP : x ∈ P.carrier := ((P.mem_frontier_iff x).mp hx.1).1
    have hyP : y ∈ P.carrier := ((P.mem_frontier_iff y).mp hy.1).1
    have hzP : a • x + b • y ∈ P.carrier := P.carrier_isConvexBody.2.1 hxP hyP ha hb hab
    have hcl : IsClosed P.carrier := P.compact.isClosed
    rw [frontier, hcl.closure_eq]
    refine ⟨hzP, fun hint => ?_⟩
    have hpi : piW w.1 (a • x + b • y) = piW w.1 x := by
      rw [map_add, map_smul, map_smul, ← hxy, ← add_smul, hab, one_smul]
    have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
      hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
    exact hx.2.2 hmem_int
  exact P.genDirs_subset_segmentFreeDirs hw x hx.1 y hy.1 hne hseg ⟨t, ht.symm⟩

lemma polytope_uVec_add_two_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) :
    uVec e1 e2 (θ + 2 * Real.pi) = uVec e1 e2 θ := by
  simp [uVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma polytope_uVec_add_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) :
    uVec e1 e2 (θ + Real.pi) = -uVec e1 e2 θ := by
  simp only [uVec, Real.cos_add_pi, Real.sin_add_pi]
  module

lemma polytope_uVec_add_int_mul_two_pi {w : R3} (e1 e2 : Perp w) (θ : ℝ) (k : ℤ) :
    uVec e1 e2 (θ + k * (2 * Real.pi)) = uVec e1 e2 θ := by
  simp [uVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma polytope_polarShadowProj_periodic (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    polarShadowProj K w e1 e2 (θ + 2 * Real.pi) = polarShadowProj K w e1 e2 θ := by
  simp [polarShadowProj, polytope_uVec_add_two_pi]

lemma polytope_polarShadowCurve_periodic (K : Set R3) (w : R3) (e1 e2 : Perp w) (θ : ℝ) :
    polarShadowCurve K w e1 e2 (θ + 2 * Real.pi) = polarShadowCurve K w e1 e2 θ := by
  simp [polarShadowCurve, polytope_polarShadowProj_periodic]

lemma polytope_inner_uVec_e1 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    inner ℝ (uVec e1 e2 θ) e1 = Real.cos θ := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  simp [uVec, inner_add_left, inner_smul_left, h.1, h21]

lemma polytope_inner_uVec_e2 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    inner ℝ (uVec e1 e2 θ) e2 = Real.sin θ := by
  simp [uVec, inner_add_left, inner_smul_left, h.2.1, h.2.2]

lemma polytope_norm_uVec {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (θ : ℝ) :
    ‖uVec e1 e2 θ‖ = 1 := by
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  have hsq : ‖uVec e1 e2 θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [uVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, h.1, h.2.1, h.2.2, h21,
      one_pow, mul_one, mul_zero, add_zero, zero_add]
    have := Real.cos_sq_add_sin_sq θ
    linarith
  nlinarith [norm_nonneg (uVec e1 e2 θ)]

lemma polytope_uVec_eq_iff {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α β : ℝ) :
    uVec e1 e2 α = uVec e1 e2 β ↔ ∃ k : ℤ, β - α = k * (2 * Real.pi) := by
  constructor
  · intro heq
    have hc : Real.cos α = Real.cos β := by
      have := congrArg (fun z : Perp w => inner ℝ z e1) heq
      rwa [polytope_inner_uVec_e1 h, polytope_inner_uVec_e1 h] at this
    have hs : Real.sin α = Real.sin β := by
      have := congrArg (fun z : Perp w => inner ℝ z e2) heq
      rwa [polytope_inner_uVec_e2 h, polytope_inner_uVec_e2 h] at this
    have hcos1 : Real.cos (β - α) = 1 := by
      rw [Real.cos_sub, ← hc, ← hs]
      have := Real.cos_sq_add_sin_sq α
      linarith
    have hsin0 : Real.sin ((β - α) / 2) = 0 := by
      have h2 := Real.cos_two_mul ((β - α) / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
      have hsq := Real.cos_sq_add_sin_sq ((β - α) / 2)
      nlinarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hβ : β = α + k * (2 * Real.pi) := by linarith
    rw [hβ, polytope_uVec_add_int_mul_two_pi]

lemma polytope_uVec_eq_of_abs_sub_lt {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2)
    {α β : ℝ} (hdist : |β - α| < 2 * Real.pi) (heq : uVec e1 e2 α = uVec e1 e2 β) :
    α = β := by
  obtain ⟨k, hk⟩ := (polytope_uVec_eq_iff h α β).mp heq
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_abs : |(k : ℝ)| < 1 := by
    rw [hk, abs_mul, abs_of_pos hpi] at hdist
    nlinarith
  have hk0 : k = 0 := by
    rw [← Int.cast_abs] at hk_abs
    have hlt : |k| < 1 := by exact_mod_cast hk_abs
    have h2 := abs_lt.mp hlt
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

lemma polytope_perp_expand {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    (z : Perp w.1) :
    z = inner ℝ z e1 • e1 + inner ℝ z e2 • e2 := by
  have hw0 : w.1 ≠ 0 := by
    intro h0; have := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at this; norm_num at this
  have hdim : Module.finrank ℝ (Perp w.1) = 2 := finrank_perp_eq_two w
  let f : Fin 2 → Perp w.1 := ![e1, e2]
  have h12 : inner ℝ (e1 : R3) (e2 : R3) = 0 := h.2.2
  have h21 : inner ℝ (e2 : R3) (e1 : R3) = 0 := by rw [real_inner_comm]; exact h12
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, h.1, h.2.1, h12, h21]
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, hdim]
  let r : Perp w.1 := z - inner ℝ z e1 • e1 - inner ℝ z e2 • e2
  have hr_orth : ∀ i : Fin 2, inner ℝ r (f i) = 0 := by
    intro i
    fin_cases i
    · change inner ℝ r e1 = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, h.1]
      rw [real_inner_comm e1 e2, h.2.2]; ring
    · change inner ℝ r e2 = 0
      simp only [r, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, h.2.1, h.2.2]
      ring
  have hr_mem : r ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨i, rfl⟩; rw [real_inner_comm]; exact hr_orth i
    | zero => exact inner_zero_left r
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hr_mem
  have : z - (inner ℝ z e1 • e1 + inner ℝ z e2 • e2) = 0 := by
    rw [sub_add_eq_sub_sub]; exact hr_mem
  exact sub_eq_zero.mp this

lemma polytope_norm_sq_perp_expand {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    (z : Perp w.1) :
    ‖z‖ ^ 2 = inner ℝ z e1 ^ 2 + inner ℝ z e2 ^ 2 := by
  have h1 := polytope_perp_expand h z
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h.2.2
  conv_lhs => rw [← real_inner_self_eq_norm_sq, h1]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, h.1, h.2.1, h.2.2, h21,
    one_pow, mul_one, mul_zero, add_zero, zero_add]
  ring

lemma polytope_exists_angle_of_ne_zero {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    {z : Perp w.1} (hz : z ≠ 0) :
    ∃ α : ℝ, z = ‖z‖ • uVec e1 e2 α := by
  let c : ℂ := ⟨inner ℝ z e1, inner ℝ z e2⟩
  have hcnorm : ‖c‖ = ‖z‖ := by
    have h1 : ‖c‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, polytope_norm_sq_perp_expand h z]
      simp [c, sq]
    nlinarith [norm_nonneg c, norm_nonneg z]
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hcnorm; exact hz (norm_eq_zero.mp hcnorm.symm)
  have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨Complex.arg c, ?_⟩
  conv_lhs => rw [polytope_perp_expand h z]
  simp only [uVec, smul_add, smul_smul]
  have hcos : ‖z‖ * Real.cos (Complex.arg c) = inner ℝ z e1 := by
    rw [Complex.cos_arg hc0, hcnorm]; field_simp [hnpos.ne']; rfl
  have hsin : ‖z‖ * Real.sin (Complex.arg c) = inner ℝ z e2 := by
    rw [Complex.sin_arg, hcnorm]; field_simp [hnpos.ne']; rfl
  rw [hcos, hsin]

def cross2D {w : R3} (e1 e2 : Perp w) (a b : Perp w) : ℝ :=
  inner ℝ a e1 * inner ℝ b e2 - inner ℝ a e2 * inner ℝ b e1

lemma cross2D_uVec {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α β : ℝ) :
    cross2D e1 e2 (uVec e1 e2 α) (uVec e1 e2 β) = Real.sin (β - α) := by
  simp only [cross2D, polytope_inner_uVec_e1 h, polytope_inner_uVec_e2 h, Real.sin_sub]
  ring

lemma cross2D_swap {w : R3} (e1 e2 a b : Perp w) :
    cross2D e1 e2 b a = -cross2D e1 e2 a b := by
  simp only [cross2D]; ring

lemma cross2D_smul_left {w : R3} (e1 e2 : Perp w) (r : ℝ) (a b : Perp w) :
    cross2D e1 e2 (r • a) b = r * cross2D e1 e2 a b := by
  simp only [cross2D, inner_smul_left, RCLike.conj_to_real]; ring

lemma cross2D_smul_right {w : R3} (e1 e2 : Perp w) (r : ℝ) (a b : Perp w) :
    cross2D e1 e2 a (r • b) = r * cross2D e1 e2 a b := by
  simp only [cross2D, inner_smul_left, RCLike.conj_to_real]; ring

lemma cross2D_ne_zero_of_linIndep {w : S2} {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    {a b : Perp w.1} (hli : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    cross2D e1 e2 a b ≠ 0 := by
  intro h0
  have ha0 : a ≠ 0 := fun ha => by
    have := hli 1 0 (by simp [ha]); norm_num at this
  set a₁ := inner ℝ a e1
  set a₂ := inner ℝ a e2
  set b₁ := inner ℝ b e1
  set b₂ := inner ℝ b e2
  have ha_exp : a = a₁ • e1 + a₂ • e2 := polytope_perp_expand h a
  have hb_exp : b = b₁ • e1 + b₂ • e2 := polytope_perp_expand h b
  have hpair : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    by_contra hboth; push Not at hboth
    rw [hboth.1, hboth.2, zero_smul, zero_smul, add_zero] at ha_exp
    exact ha0 ha_exp
  rcases hpair with ha1 | ha2
  · have hcomb : (-b₁) • a + a₁ • b = 0 := by
      rw [ha_exp, hb_exp]
      have hdet : (-b₁) * a₂ + a₁ * b₂ = 0 := by
        simp only [cross2D] at h0; linarith
      calc (-b₁) • (a₁ • e1 + a₂ • e2) + a₁ • (b₁ • e1 + b₂ • e2)
          = ((-b₁) * a₁ + a₁ * b₁) • e1 + ((-b₁) * a₂ + a₁ * b₂) • e2 := by module
        _ = 0 := by rw [hdet]; simp [mul_comm]
    exact ha1 (hli _ _ hcomb).2
  · have hcomb : (-b₂) • a + a₂ • b = 0 := by
      rw [ha_exp, hb_exp]
      have hdet : (-b₂) * a₁ + a₂ * b₁ = 0 := by
        simp only [cross2D] at h0; linarith
      calc (-b₂) • (a₁ • e1 + a₂ • e2) + a₂ • (b₁ • e1 + b₂ • e2)
          = ((-b₂) * a₁ + a₂ * b₁) • e1 + ((-b₂) * a₂ + a₂ * b₂) • e2 := by module
        _ = 0 := by rw [hdet]; simp [mul_comm]
    exact ha2 (hli _ _ hcomb).2

lemma IrredundantPolytope.gauge_piW_pos (P : IrredundantPolytope) (w : S2) {u : Perp w.1}
    (hu : u ≠ 0) :
    0 < gauge (piW w.1 '' P.carrier) u := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have h0int : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
  rcases h0int with ⟨r, hr, hball⟩
  obtain ⟨R, hR⟩ := hDcomp.isBounded.subset_closedBall (0 : Perp w.1)
  have hRpos : 0 < max R 1 := by positivity
  have hne : {t : ℝ | 0 < t ∧ u ∈ t • D}.Nonempty := by
    let t : ℝ := 2 * ‖u‖ / r
    have htpos : 0 < t := div_pos (mul_pos two_pos (norm_pos_iff.mpr hu)) hr
    refine ⟨t, htpos, t⁻¹ • u, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
      have heq : t⁻¹ * ‖u‖ = r / 2 := by
        simp only [t]
        field_simp [hr.ne', (norm_pos_iff.mpr hu).ne']
      rw [heq]; linarith
    · dsimp only
      rw [smul_inv_smul₀ htpos.ne']
  have hlb : ‖u‖ / max R 1 ≤ gauge D u := by
    apply le_csInf hne
    rintro t ⟨htpos, y, hyD, rfl⟩
    have hyR : ‖y‖ ≤ max R 1 := by
      have := hR hyD
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left R 1)
    rw [norm_smul, Real.norm_of_nonneg htpos.le, div_le_iff₀ hRpos]
    exact mul_le_mul_of_nonneg_left hyR htpos.le
  exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hu) hRpos) hlb

lemma IrredundantPolytope.gauge_piW_eq_inv_of_mem_frontier (P : IrredundantPolytope) (w : S2)
    {z u : Perp w.1} (hz : z ∈ frontier (piW w.1 '' P.carrier)) {c : ℝ} (hc : 0 < c)
    (hzu : z = c • u) :
    gauge (piW w.1 '' P.carrier) u = c⁻¹ := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have hDconv : Convex ℝ D := P.carrier_isConvexBody.2.1.linear_image (piW w.1).toLinearMap
  have h0int : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  have hzD : z ∈ D := by have := hz.1; rwa [hDcomp.isClosed.closure_eq] at this
  have hle : gauge D u ≤ c⁻¹ := by
    unfold gauge
    refine csInf_le ?_ ?_
    · exact ⟨0, fun _ ht => ht.1.le⟩
    refine ⟨inv_pos.mpr hc, z, hzD, ?_⟩
    dsimp only
    rw [hzu, inv_smul_smul₀ hc.ne']
  have hge : c⁻¹ ≤ gauge D u := by
    by_contra hlt
    push Not at hlt
    have hne : {t : ℝ | 0 < t ∧ u ∈ t • D}.Nonempty :=
      ⟨c⁻¹, inv_pos.mpr hc, z, hzD, by dsimp only; rw [hzu, inv_smul_smul₀ hc.ne']⟩
    obtain ⟨t, ⟨htpos, y, hyD, hty⟩, htc⟩ := exists_lt_of_csInf_lt hne hlt
    have hct1 : c * t < 1 := by
      have := mul_lt_mul_of_pos_left htc hc
      rwa [mul_inv_cancel₀ hc.ne'] at this
    have hz_eq : z = (c * t) • y := by rw [hzu, ← hty, smul_smul]
    have hz_int : z ∈ interior D :=
      hz_eq ▸ polytope_convex_smul_mem_interior hDconv h0int hyD (mul_nonneg hc.le htpos.le) hct1
    exact hz.2 hz_int
  exact le_antisymm hle hge

lemma IrredundantPolytope.polarShadowProj_eq_of_mem_frontier (P : IrredundantPolytope) (w : S2)
    {e1 e2 : Perp w.1} {z : Perp w.1} (hz : z ∈ frontier (piW w.1 '' P.carrier))
    {θ c : ℝ} (hc : 0 < c) (hzu : z = c • uVec e1 e2 θ) :
    polarShadowProj P.carrier w.1 e1 e2 θ = z := by
  unfold polarShadowProj projPlane
  rw [P.gauge_piW_eq_inv_of_mem_frontier w hz hc hzu, inv_inv]
  exact hzu.symm

lemma IrredundantPolytope.polarShadowProj_injOn_of_diam_lt (P : IrredundantPolytope) (w : S2)
    {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2) {S : Set ℝ}
    (hS : ∀ α ∈ S, ∀ β ∈ S, |β - α| < 2 * Real.pi) :
    Set.InjOn (polarShadowProj P.carrier w.1 e1 e2) S := by
  intro α hα β hβ heq
  have huα : uVec e1 e2 α ≠ 0 := by
    intro h0; have := polytope_norm_uVec h α; rw [h0, norm_zero] at this; norm_num at this
  have huβ : uVec e1 e2 β ≠ 0 := by
    intro h0; have := polytope_norm_uVec h β; rw [h0, norm_zero] at this; norm_num at this
  have hgα : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 α))⁻¹ :=
    inv_pos.mpr (P.gauge_piW_pos w huα)
  have hgβ : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 β))⁻¹ :=
    inv_pos.mpr (P.gauge_piW_pos w huβ)
  have hnorm := congrArg norm heq
  simp only [polarShadowProj, projPlane, norm_smul, Real.norm_of_nonneg hgα.le,
    Real.norm_of_nonneg hgβ.le, polytope_norm_uVec h, mul_one] at hnorm
  have hu_eq : uVec e1 e2 α = uVec e1 e2 β := by
    simp only [polarShadowProj, projPlane] at heq
    rw [hnorm] at heq
    exact smul_right_injective (Perp w.1) hgβ.ne' heq
  exact polytope_uVec_eq_of_abs_sub_lt h (hS α hα β hβ) hu_eq

lemma IrredundantPolytope.shadowBoundary_eq_biUnion_shadowEdges (P : IrredundantPolytope)
    {w : S2} (hw : w ∈ P.genDirs) {e1 e2 : Perp w.1} (h : IsOrthonormalPair e1 e2)
    (hγ_cont : Continuous (polarShadowCurve P.carrier w.1 e1 e2))
    (hγ_img : polarShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1)
    (hγ_mem : ∀ θ, polarShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (polarShadowCurve P.carrier w.1 e1 e2 θ) =
        polarShadowProj P.carrier w.1 e1 e2 θ) :
    shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2 := by
  let γ := polarShadowCurve P.carrier w.1 e1 e2
  let U : Set R3 := ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2
  apply Set.Subset.antisymm
  · intro x hx
    have hUclosed : IsClosed U := by
      apply (P.shadowEdges w).finite_toSet.isClosed_biUnion
      intro e _
      exact P.compact.isClosed.inter
        ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
    have hx_img : x ∈ γ '' Set.Icc 0 (2 * Real.pi) := hγ_img.symm ▸ hx
    rcases hx_img with ⟨θ₀, _, rfl⟩
    have hγ_inj : Set.InjOn γ (Set.Ioo θ₀ (θ₀ + 1)) := by
      intro α hα β hβ heq
      have hproj : polarShadowProj P.carrier w.1 e1 e2 α =
          polarShadowProj P.carrier w.1 e1 e2 β := by
        rw [← (hγ_mem α).2, ← (hγ_mem β).2]
        exact congrArg (piW w.1) heq
      apply P.polarShadowProj_injOn_of_diam_lt w h (S := Set.Ioo θ₀ (θ₀ + 1)) _ hα hβ hproj
      intro a ha b hb
      rw [abs_lt]
      have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    let B : Set ℝ := {θ ∈ Set.Ioo θ₀ (θ₀ + 1) | γ θ ∈ P.vertices}
    have hBfin : B.Finite := by
      have himg : (γ '' B).Finite := P.vertices_finite.subset (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ.2)
      exact Set.Finite.of_finite_image himg (hγ_inj.mono fun _ hθ => hθ.1)
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ θ ∈ Set.Ioo θ₀ (θ₀ + δ), γ θ ∉ P.vertices := by
      by_cases hBne : B.Nonempty
      · let Bf : Finset ℝ := hBfin.toFinset
        have hBfne : Bf.Nonempty := by
          rcases hBne with ⟨b, hb⟩
          exact ⟨b, hBfin.mem_toFinset.mpr hb⟩
        let bMin := Bf.min' hBfne
        have hbMin_mem : bMin ∈ B := hBfin.mem_toFinset.mp (Finset.min'_mem Bf hBfne)
        refine ⟨min 1 (bMin - θ₀), lt_min one_pos (by linarith [hbMin_mem.1.1]),
          min_le_left _ _, fun θ hθ hv => ?_⟩
        have hθB : θ ∈ B := ⟨⟨hθ.1, by linarith [hθ.2, min_le_left 1 (bMin - θ₀)]⟩, hv⟩
        have hle : bMin ≤ θ := Finset.min'_le Bf θ (hBfin.mem_toFinset.mpr hθB)
        linarith [hθ.2, min_le_right 1 (bMin - θ₀)]
      · rw [Set.not_nonempty_iff_eq_empty] at hBne
        refine ⟨1, one_pos, le_refl 1, fun θ hθ hv => ?_⟩
        have : θ ∈ B := ⟨hθ, hv⟩
        rw [hBne] at this; exact this
    rcases hδ_ex with ⟨δ, hδpos, _, hnoV⟩
    let seq : ℕ → ℝ := fun n => θ₀ + δ / ((n : ℝ) + 2)
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 θ₀) := by
      have h0 : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h0
    have hγ_tendsto : Filter.Tendsto (fun n => γ (seq n)) Filter.atTop (𝓝 (γ θ₀)) :=
      (hγ_cont.tendsto θ₀).comp hseq_tendsto
    have hmemU : ∀ n : ℕ, γ (seq n) ∈ U := by
      intro n
      have hθ : seq n ∈ Set.Ioo θ₀ (θ₀ + δ) := by
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        refine ⟨lt_add_of_pos_right _ (by positivity : 0 < δ / ((n : ℝ) + 2)), ?_⟩
        simp only [seq, add_lt_add_iff_left]
        exact div_lt_self hδpos hn2
      have hsub := P.shadowBoundary_subset_vertices_union_shadowEdges hw (hγ_mem (seq n)).1
      rcases hsub with hv | hopen
      · exact absurd hv (hnoV (seq n) hθ)
      · rcases mem_iUnion₂.mp hopen with ⟨e, he, hze⟩
        have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
        refine mem_biUnion he ?_
        rw [P.edgeSegment_eq_segment he_edge]
        exact openSegment_subset_segment ℝ _ _ hze
    exact hUclosed.mem_of_tendsto hγ_tendsto (Filter.Eventually.of_forall hmemU)
  · intro x hx
    rcases mem_iUnion₂.mp hx with ⟨e, he, hxe⟩
    exact P.edgeSegment_subset_shadowBoundary he hxe

end

end Hadwiger3D

end

/- Background · Polytope · ShadowCurve -/
section

open Set Metric
open scoped ENNReal Topology

namespace Hadwiger3D

noncomputable section

lemma polytope_curveVar_comp_add (C : Set R3) (γ : ℝ → R3) (d a b : ℝ) :
    curveVar C (fun θ => γ (θ + d)) a b = curveVar C γ (a + d) (b + d) := by
  unfold curveVar
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    let t' : Fin (n + 1) → ℝ := fun i => t i + d
    have ht' : Monotone t' := fun i j hij => by dsimp only [t']; linarith [ht hij]
    have hmem' : ∀ i, t' i ∈ Set.Icc (a + d) (b + d) := fun i =>
      ⟨by dsimp only [t']; linarith [(hmem i).1], by dsimp only [t']; linarith [(hmem i).2]⟩
    exact le_iSup_of_le n <| le_iSup_of_le t' <| le_iSup_of_le ht' <| le_iSup_of_le hmem' le_rfl
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    let t' : Fin (n + 1) → ℝ := fun i => t i - d
    have ht' : Monotone t' := fun i j hij => by dsimp only [t']; linarith [ht hij]
    have hmem' : ∀ i, t' i ∈ Set.Icc a b := fun i =>
      ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩
    have heq : (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))) =
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t' i.succ + d) - γ (t' i.castSucc + d))) := by
      congr 1; ext i; simp [t']
    rw [heq]
    exact le_iSup_of_le n <| le_iSup_of_le t' <| le_iSup_of_le ht' <| le_iSup_of_le hmem' le_rfl

lemma polytope_curveVar_periodic_shift {C : Set R3} {γ : ℝ → R3}
    (hper : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    (hadd : ∀ a b c, a ≤ b → b ≤ c → curveVar C γ a c = curveVar C γ a b + curveVar C γ b c)
    (θ₀ : ℝ) :
    curveVar C γ θ₀ (θ₀ + 2 * Real.pi) = curveVar C γ 0 (2 * Real.pi) := by
  have hper_int : ∀ (k : ℤ) (θ : ℝ), γ (θ + k * (2 * Real.pi)) = γ θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have : θ + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) =
          (θ + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [this, hper, ih]
    | pred n ih =>
      intro θ
      have h1 : γ (θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi) =
          γ (θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi)) := hper _
      have h2 : θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi =
          θ + (-(n : ℤ) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [← h1, h2, ih]
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
  let r : ℝ := θ₀ - k * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le (θ₀ / (2 * Real.pi)))
    linarith
  have hr1 : r < 2 * Real.pi := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi)))
    linarith
  have hshift1 : curveVar C γ θ₀ (θ₀ + 2 * Real.pi) = curveVar C γ r (r + 2 * Real.pi) := by
    have h1 := polytope_curveVar_comp_add C γ (k * (2 * Real.pi)) r (r + 2 * Real.pi)
    have hfn : (fun θ => γ (θ + k * (2 * Real.pi))) = γ := funext (hper_int k)
    rw [hfn] at h1
    have hle1 : r + k * (2 * Real.pi) = θ₀ := by simp [r]
    have hle2 : r + 2 * Real.pi + k * (2 * Real.pi) = θ₀ + 2 * Real.pi := by simp [r]; ring
    rw [hle1, hle2] at h1
    exact h1.symm
  have hshift2 : curveVar C γ (2 * Real.pi) (2 * Real.pi + r) = curveVar C γ 0 r := by
    have h1 := polytope_curveVar_comp_add C γ (2 * Real.pi) 0 r
    have hfn : (fun θ => γ (θ + 2 * Real.pi)) = γ := funext hper
    rw [hfn, zero_add, add_comm r (2 * Real.pi)] at h1
    exact h1.symm
  rw [hshift1, hadd r (2 * Real.pi) (r + 2 * Real.pi) hr1.le (by linarith),
    add_comm r (2 * Real.pi), hshift2, add_comm, hadd 0 r (2 * Real.pi) hr0 hr1.le]

private lemma sum_fin_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsucc : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => rfl
    simp_rw [hsucc]
    rw [ih (fun i => f i.castSucc), Fin.succ_last, Fin.castSucc_zero]
    ring

lemma polytope_curveVar_monotone_segment {C : Set R3} {γ : ℝ → R3} {p v : R3} {s : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hg_nonneg : ∀ x, 0 ≤ gauge C x)
    (hg_smul : ∀ r : ℝ, 0 ≤ r → ∀ x, gauge C (r • x) = r * gauge C x)
    (hγ : ∀ θ ∈ Set.Icc a b, γ θ = p + s θ • v)
    (hs : MonotoneOn s (Set.Icc a b)) :
    curveVar C γ a b = ENNReal.ofReal ((s b - s a) * gauge C v) := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    have hterm : ∀ i : Fin n,
        gauge C (γ (t i.succ) - γ (t i.castSucc)) =
          (s (t i.succ) - s (t i.castSucc)) * gauge C v := by
      intro i
      rw [hγ _ (hmem i.succ), hγ _ (hmem i.castSucc)]
      have hdiff : (p + s (t i.succ) • v) - (p + s (t i.castSucc) • v) =
          (s (t i.succ) - s (t i.castSucc)) • v := by module
      rw [hdiff]
      have hds : 0 ≤ s (t i.succ) - s (t i.castSucc) :=
        sub_nonneg.mpr (hs (hmem i.castSucc) (hmem i.succ) (ht (Fin.castSucc_le_succ i)))
      exact hg_smul _ hds v
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hs (hmem i.castSucc) (hmem i.succ) (ht (Fin.castSucc_le_succ i))))
        (hg_nonneg v)]
    rw [← Finset.sum_mul, sum_fin_sub (fun i => s (t i))]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (hg_nonneg v)
    have h1 : s a ≤ s (t 0) := hs (left_mem_Icc.mpr hab) (hmem 0) (hmem 0).1
    have h2 : s (t (Fin.last n)) ≤ s b := hs (hmem _) (right_mem_Icc.mpr hab) (hmem _).2
    linarith
  · let t : Fin 2 → ℝ := ![a, b]
    have ht : Monotone t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [t, hab] at hij ⊢
    have hmem : ∀ i : Fin 2, t i ∈ Set.Icc a b := by
      intro i; fin_cases i
      · exact left_mem_Icc.mpr hab
      · exact right_mem_Icc.mpr hab
    refine le_trans ?_ (le_iSup_of_le 1 <| le_iSup_of_le t <| le_iSup_of_le ht <|
      le_iSup_of_le hmem le_rfl)
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero]
    change ENNReal.ofReal ((s b - s a) * gauge C v) ≤ ENNReal.ofReal (gauge C (γ b - γ a))
    rw [hγ b (right_mem_Icc.mpr hab), hγ a (left_mem_Icc.mpr hab)]
    have hdiff : (p + s b • v) - (p + s a • v) = (s b - s a) • v := by module
    rw [hdiff, hg_smul _ (sub_nonneg.mpr (hs (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)) v]

lemma polytope_curveVar_tiling {α : Type*} {C : Set R3} {γ : ℝ → R3}
    (hadd : ∀ a b c, a ≤ b → b ≤ c → curveVar C γ a c = curveVar C γ a b + curveVar C γ b c)
    {l r : α → ℝ} :
    ∀ (k : ℕ) (S : Finset α) (A B : ℝ),
      S.card = k → A < B →
      (∀ e ∈ S, A ≤ l e ∧ l e < r e ∧ r e ≤ B) →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint (Set.Ioo (l e₁) (r e₁)) (Set.Ioo (l e₂) (r e₂))) →
      (⋃ e ∈ S, Set.Icc (l e) (r e) = Set.Icc A B) →
      curveVar C γ A B = ∑ e ∈ S, curveVar C γ (l e) (r e) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S A B hcard hAB _ _ hcov
    rw [Finset.card_eq_zero.mp hcard] at hcov
    have hA : A ∈ Set.Icc A B := left_mem_Icc.mpr hAB.le
    rw [← hcov] at hA
    simp at hA
  | succ m ih =>
    intro S A B hcard hAB hbounds hdisj hcov
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image S l hSne
    have hl0 : l e₀ = A := by
      have hA : A ∈ ⋃ e ∈ S, Set.Icc (l e) (r e) := hcov ▸ left_mem_Icc.mpr hAB.le
      rcases mem_iUnion₂.mp hA with ⟨e₁, he₁, hAe₁⟩
      exact le_antisymm ((hmin e₁ he₁).trans hAe₁.1) (hbounds e₀ he₀).1
    have hright : ∀ e ∈ S.erase e₀, r e₀ ≤ l e := by
      intro e he
      have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
      have heS : e ∈ S := (Finset.mem_erase.mp he).2
      by_contra hlt
      push Not at hlt
      have hle0 : l e₀ ≤ l e := hmin e heS
      have hlt_r : l e < min (r e₀) (r e) := lt_min hlt (hbounds e heS).2.1
      let mid : ℝ := (l e + min (r e₀) (r e)) / 2
      have h1 : mid ∈ Set.Ioo (l e₀) (r e₀) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_left (r e₀) (r e)]⟩
      have h2 : mid ∈ Set.Ioo (l e) (r e) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_right (r e₀) (r e)]⟩
      exact Set.disjoint_left.mp (hdisj e₀ he₀ e heS hne.symm) h1 h2
    rcases eq_or_lt_of_le (hbounds e₀ he₀).2.2 with hrB | hrB
    · have herase : S.erase e₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have h1 := hright e he
        have h2 := hbounds e (Finset.mem_erase.mp he).2
        linarith
      rw [← Finset.add_sum_erase S _ he₀, herase, Finset.sum_empty, add_zero, hl0, hrB]
    · let S' := S.erase e₀
      have hcard' : S'.card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
      have hcov' : ⋃ e ∈ S', Set.Icc (l e) (r e) = Set.Icc (r e₀) B := by
        apply Set.Subset.antisymm
        · intro t ht
          rcases mem_iUnion₂.mp ht with ⟨e, he, hte⟩
          exact ⟨(hright e he).trans hte.1, hte.2.trans (hbounds e (Finset.mem_erase.mp he).2).2.2⟩
        · intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | hgt
          · have hcl : IsClosed (⋃ e ∈ S', Set.Icc (l e) (r e)) :=
              S'.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc
            let seq : ℕ → ℝ := fun n => r e₀ + (B - r e₀) / ((n : ℝ) + 2)
            have htend : Filter.Tendsto seq Filter.atTop (𝓝 (r e₀)) := by
              have h0 : Filter.Tendsto (fun n : ℕ => (B - r e₀) / ((n : ℝ) + 2))
                  Filter.atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop
                  (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
              simpa using tendsto_const_nhds.add h0
            refine hcl.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
            have hpos : 0 < B - r e₀ := by linarith
            have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hltB : seq n < B := by simp only [seq]; linarith [div_lt_self hpos hn2]
            have hgt0 : r e₀ < seq n := by
              simp only [seq]; linarith [div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
            have hmemAB : seq n ∈ Set.Icc A B :=
              ⟨(hbounds e₀ he₀).1.trans ((hbounds e₀ he₀).2.1.le.trans hgt0.le), hltB.le⟩
            rcases mem_iUnion₂.mp (hcov.symm ▸ hmemAB) with ⟨e, heS, hte⟩
            have hne : e ≠ e₀ := by intro heq; subst heq; linarith [hte.2]
            exact mem_biUnion (Finset.mem_erase.mpr ⟨hne, heS⟩) hte
          · have hmemAB : t ∈ Set.Icc A B :=
              ⟨(hbounds e₀ he₀).1.trans ((hbounds e₀ he₀).2.1.le.trans hgt.le), ht.2⟩
            rcases mem_iUnion₂.mp (hcov.symm ▸ hmemAB) with ⟨e, heS, hte⟩
            have hne : e ≠ e₀ := by intro heq; subst heq; linarith [hte.2]
            exact mem_biUnion (Finset.mem_erase.mpr ⟨hne, heS⟩) hte
      have hih := ih S' (r e₀) B hcard' hrB
        (fun e he => ⟨hright e he, (hbounds e (Finset.mem_erase.mp he).2).2.1,
          (hbounds e (Finset.mem_erase.mp he).2).2.2⟩)
        (fun e₁ he₁ e₂ he₂ hne => hdisj e₁ (Finset.mem_erase.mp he₁).2 e₂
          (Finset.mem_erase.mp he₂).2 hne)
        hcov'
      rw [← Finset.add_sum_erase S _ he₀, ← hih, hl0]
      exact hadd A (r e₀) B (hl0 ▸ (hbounds e₀ he₀).2.1.le) hrB.le

private lemma oriented_segment_ray_param {w : S2} {e1 e2 : Perp w.1}
    (h : IsOrthonormalPair e1 e2) {za zb : Perp w.1} {α Δ ra rb : ℝ}
    (hra : 0 < ra) (hrb : 0 < rb) (hΔ0 : 0 < Δ) (hΔpi : Δ < Real.pi)
    (hza : za = ra • uVec e1 e2 α) (hzb : zb = rb • uVec e1 e2 (α + Δ)) :
    let s : ℝ → ℝ := fun φ =>
      (ra * Real.sin φ) / (ra * Real.sin φ + rb * Real.sin (Δ - φ))
    s 0 = 0 ∧ s Δ = 1 ∧ MonotoneOn s (Set.Icc 0 Δ) ∧
    (∀ φ ∈ Set.Icc 0 Δ, s φ ∈ Set.Icc 0 1) ∧
    (∀ φ ∈ Set.Ioo 0 Δ, s φ ∈ Set.Ioo 0 1) ∧
    (∀ φ ∈ Set.Icc 0 Δ, ∃ r : ℝ, 0 < r ∧ (1 - s φ) • za + s φ • zb = r • uVec e1 e2 (α + φ)) := by
  intro s
  have hsinΔ : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ0 hΔpi
  have hden_pos : ∀ φ ∈ Set.Icc 0 Δ, 0 < ra * Real.sin φ + rb * Real.sin (Δ - φ) := by
    intro φ hφ
    have h1 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans hΔpi.le)
    have h2 : 0 ≤ Real.sin (Δ - φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.2]) (by linarith [hφ.1, hΔpi])
    rcases eq_or_lt_of_le hφ.1 with rfl | hpos
    · simp only [Real.sin_zero, mul_zero, zero_add, sub_zero]
      exact mul_pos hrb hsinΔ
    · have h1' : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hpos (lt_of_le_of_lt hφ.2 hΔpi)
      have : 0 < ra * Real.sin φ := mul_pos hra h1'
      have : 0 ≤ rb * Real.sin (Δ - φ) := mul_nonneg hrb.le h2
      linarith
  have hs0 : s 0 = 0 := by simp [s]
  have hsΔ : s Δ = 1 := by
    simp only [s, sub_self, Real.sin_zero, mul_zero, add_zero]
    exact div_self (mul_pos hra hsinΔ).ne'
  have hs_mono : MonotoneOn s (Set.Icc 0 Δ) := by
    intro φ₁ hφ₁ φ₂ hφ₂ h12
    have hd1 := hden_pos φ₁ hφ₁
    have hd2 := hden_pos φ₂ hφ₂
    have hdiff : s φ₂ - s φ₁ =
        ra * rb * Real.sin Δ * Real.sin (φ₂ - φ₁) /
          ((ra * Real.sin φ₁ + rb * Real.sin (Δ - φ₁)) *
           (ra * Real.sin φ₂ + rb * Real.sin (Δ - φ₂))) := by
      simp only [s]
      rw [div_sub_div _ _ hd2.ne' hd1.ne']
      have htrig : Real.sin φ₂ * Real.sin (Δ - φ₁) - Real.sin φ₁ * Real.sin (Δ - φ₂) =
          Real.sin Δ * Real.sin (φ₂ - φ₁) := by
        simp only [Real.sin_sub]; ring
      have hnum : ra * Real.sin φ₂ * (ra * Real.sin φ₁ + rb * Real.sin (Δ - φ₁)) -
          (ra * Real.sin φ₂ + rb * Real.sin (Δ - φ₂)) * (ra * Real.sin φ₁) =
          ra * rb * (Real.sin φ₂ * Real.sin (Δ - φ₁) - Real.sin φ₁ * Real.sin (Δ - φ₂)) := by ring
      rw [hnum, htrig]; ring
    have hsin12 : 0 ≤ Real.sin (φ₂ - φ₁) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ₁.1, hφ₂.2, hΔpi])
    have hnn : 0 ≤ s φ₂ - s φ₁ := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hra.le hrb.le) hsinΔ.le) hsin12)
        (mul_pos hd1 hd2).le
    linarith
  have hs_Icc : ∀ φ ∈ Set.Icc 0 Δ, s φ ∈ Set.Icc 0 1 := fun φ hφ =>
    ⟨hs0 ▸ hs_mono (left_mem_Icc.mpr hΔ0.le) hφ hφ.1,
     hsΔ ▸ hs_mono hφ (right_mem_Icc.mpr hΔ0.le) hφ.2⟩
  have hs_Ioo : ∀ φ ∈ Set.Ioo 0 Δ, s φ ∈ Set.Ioo 0 1 := by
    intro φ hφ
    have h1 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (hφ.2.trans hΔpi)
    have h2 : 0 < Real.sin (Δ - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.2]) (by linarith [hφ.1, hΔpi])
    have hd := hden_pos φ (Ioo_subset_Icc_self hφ)
    refine ⟨div_pos (mul_pos hra h1) hd, ?_⟩
    rw [div_lt_one hd]
    linarith [mul_pos hrb h2]
  have hray : ∀ φ ∈ Set.Icc 0 Δ, ∃ r : ℝ, 0 < r ∧
      (1 - s φ) • za + s φ • zb = r • uVec e1 e2 (α + φ) := by
    intro φ hφ
    have hd := hden_pos φ hφ
    refine ⟨ra * rb * Real.sin Δ / (ra * Real.sin φ + rb * Real.sin (Δ - φ)),
      div_pos (mul_pos (mul_pos hra hrb) hsinΔ) hd, ?_⟩
    have h1s : 1 - s φ = (rb * Real.sin (Δ - φ)) / (ra * Real.sin φ + rb * Real.sin (Δ - φ)) := by
      simp only [s]; field_simp [hd.ne']; ring
    rw [hza, hzb, h1s]
    set lhs : Perp w.1 :=
      (rb * Real.sin (Δ - φ) / (ra * Real.sin φ + rb * Real.sin (Δ - φ))) • (ra • uVec e1 e2 α) +
        s φ • (rb • uVec e1 e2 (α + Δ))
    set rhs : Perp w.1 :=
      (ra * rb * Real.sin Δ / (ra * Real.sin φ + rb * Real.sin (Δ - φ))) • uVec e1 e2 (α + φ)
    have hcomb1 : inner ℝ lhs e1 = inner ℝ rhs e1 := by
      simp only [lhs, rhs, s, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        polytope_inner_uVec_e1 h]
      field_simp [hd.ne']
      simp only [Real.sin_sub, Real.cos_add]; ring
    have hcomb2 : inner ℝ lhs e2 = inner ℝ rhs e2 := by
      simp only [lhs, rhs, s, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        polytope_inner_uVec_e2 h]
      field_simp [hd.ne']
      simp only [Real.sin_sub, Real.sin_add]; ring
    rw [polytope_perp_expand h lhs, polytope_perp_expand h rhs, hcomb1, hcomb2]
  exact ⟨hs0, hsΔ, hs_mono, hs_Icc, hs_Ioo, hray⟩

private lemma mem_segment_exists_ray_angle {w : S2} {e1 e2 : Perp w.1}
    (h : IsOrthonormalPair e1 e2) {za zb z : Perp w.1} {α Δ ra rb : ℝ}
    (hra : 0 < ra) (hrb : 0 < rb) (hΔ0 : 0 < Δ) (hΔpi : Δ < Real.pi)
    (hza : za = ra • uVec e1 e2 α) (hzb : zb = rb • uVec e1 e2 (α + Δ))
    (hz : z ∈ segment ℝ za zb) :
    ∃ φ ∈ Set.Icc 0 Δ, ∃ r : ℝ, 0 < r ∧ z = r • uVec e1 e2 (α + φ) := by
  have hsinΔ : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ0 hΔpi
  have hcross_pos : 0 < cross2D e1 e2 za zb := by
    rw [hza, hzb, cross2D_smul_left, cross2D_smul_right, cross2D_uVec h]
    have : α + Δ - α = Δ := by ring
    rw [this]; positivity
  rcases hz with ⟨c₁, c₂, hc₁, hc₂, _, rfl⟩
  have hz0 : c₁ • za + c₂ • zb ≠ 0 := by
    intro h0
    have hca : cross2D e1 e2 za (c₁ • za + c₂ • zb) = 0 := by simp [h0, cross2D]
    have hcb : cross2D e1 e2 (c₁ • za + c₂ • zb) zb = 0 := by simp [h0, cross2D]
    have h1 : cross2D e1 e2 za (c₁ • za + c₂ • zb) = c₂ * cross2D e1 e2 za zb := by
      simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    have h2 : cross2D e1 e2 (c₁ • za + c₂ • zb) zb = c₁ * cross2D e1 e2 za zb := by
      simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    rw [h1] at hca; rw [h2] at hcb
    have : c₂ = 0 := (mul_eq_zero.mp hca).resolve_right hcross_pos.ne'
    have : c₁ = 0 := (mul_eq_zero.mp hcb).resolve_right hcross_pos.ne'
    linarith
  obtain ⟨θ₀, hθ₀⟩ := polytope_exists_angle_of_ne_zero h hz0
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ₀ - α) / (2 * Real.pi)⌋
  let φ : ℝ := θ₀ - α - k * (2 * Real.pi)
  have hφ0 : 0 ≤ φ := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((θ₀ - α) / (2 * Real.pi)))
    linarith
  have hφ2pi : φ < 2 * Real.pi := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((θ₀ - α) / (2 * Real.pi)))
    linarith
  have hnorm_pos : 0 < ‖c₁ • za + c₂ • zb‖ := norm_pos_iff.mpr hz0
  have hz_eq : c₁ • za + c₂ • zb = ‖c₁ • za + c₂ • zb‖ • uVec e1 e2 (α + φ) := by
    have heq : θ₀ = (α + φ) + k * (2 * Real.pi) := by simp [φ]; ring
    conv_lhs => rw [hθ₀]
    rw [heq, polytope_uVec_add_int_mul_two_pi]
  have hsin_φ : 0 ≤ Real.sin φ := by
    have h1 : 0 ≤ cross2D e1 e2 za (c₁ • za + c₂ • zb) := by
      have : cross2D e1 e2 za (c₁ • za + c₂ • zb) = c₂ * cross2D e1 e2 za zb := by
        simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      rw [this]; exact mul_nonneg hc₂ hcross_pos.le
    rw [hz_eq, hza, cross2D_smul_left, cross2D_smul_right, cross2D_uVec h] at h1
    have hsub : α + φ - α = φ := by ring
    rw [hsub] at h1
    have hpos : 0 < ra * ‖c₁ • za + c₂ • zb‖ := mul_pos hra hnorm_pos
    have h1' : 0 ≤ (ra * ‖c₁ • za + c₂ • zb‖) * Real.sin φ := by
      have hnorm_eq : ‖c₁ • ra • uVec e1 e2 α + c₂ • zb‖ = ‖c₁ • za + c₂ • zb‖ := by rw [← hza]
      rw [hnorm_eq] at h1; linarith
    exact nonneg_of_mul_nonneg_right h1' hpos
  have hφ_le_pi : φ ≤ Real.pi := by
    by_contra hgt; push Not at hgt
    have hneg : Real.sin φ < 0 := by
      have : Real.sin (φ - Real.pi) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    linarith
  have hsin_Δφ : 0 ≤ Real.sin (Δ - φ) := by
    have h1 : 0 ≤ cross2D e1 e2 (c₁ • za + c₂ • zb) zb := by
      have : cross2D e1 e2 (c₁ • za + c₂ • zb) zb = c₁ * cross2D e1 e2 za zb := by
        simp only [cross2D, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      rw [this]; exact mul_nonneg hc₁ hcross_pos.le
    rw [hz_eq, hzb, cross2D_smul_left, cross2D_smul_right, cross2D_uVec h] at h1
    have hsub : α + Δ - (α + φ) = Δ - φ := by ring
    rw [hsub] at h1
    have hpos : 0 < ‖c₁ • za + c₂ • zb‖ * rb := mul_pos hnorm_pos hrb
    have h1' : 0 ≤ (‖c₁ • za + c₂ • zb‖ * rb) * Real.sin (Δ - φ) := by
      have hnorm_eq : ‖c₁ • za + c₂ • rb • uVec e1 e2 (α + Δ)‖ = ‖c₁ • za + c₂ • zb‖ := by
        rw [← hzb]
      rw [hnorm_eq] at h1; linarith
    exact nonneg_of_mul_nonneg_right h1' hpos
  have hφ_le_Δ : φ ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hneg : Real.sin (Δ - φ) < 0 := by
      have : Real.sin (φ - Δ) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hneg' : Real.sin (Δ - φ) = -Real.sin (φ - Δ) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    linarith
  exact ⟨φ, ⟨hφ0, hφ_le_Δ⟩, ‖c₁ • za + c₂ • zb‖, hnorm_pos, hz_eq⟩

theorem polytope_shadowCurve_var_aux (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.genDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) {C : Set R3}
    (hg_nonneg : ∀ x, 0 ≤ gauge C x)
    (hg_smul : ∀ r : ℝ, 0 ≤ r → ∀ x, gauge C (r • x) = r * gauge C x)
    (hg_sym : ∀ x, gauge C (-x) = gauge C x)
    (hvar_add : ∀ a b c, a ≤ b → b ≤ c →
      curveVar C (polarShadowCurve P.carrier w.1 e1 e2) a c =
        curveVar C (polarShadowCurve P.carrier w.1 e1 e2) a b +
        curveVar C (polarShadowCurve P.carrier w.1 e1 e2) b c)
    (hγ_cont : Continuous (polarShadowCurve P.carrier w.1 e1 e2))
    (hγ_img : polarShadowCurve P.carrier w.1 e1 e2 '' Set.Icc 0 (2 * Real.pi) =
      shadowBoundary P.carrier w.1)
    (hγ_mem : ∀ θ, polarShadowCurve P.carrier w.1 e1 e2 θ ∈ shadowBoundary P.carrier w.1 ∧
      piW w.1 (polarShadowCurve P.carrier w.1 e1 e2 θ) =
        polarShadowProj P.carrier w.1 e1 e2 θ) :
    curveVar C (polarShadowCurve P.carrier w.1 e1 e2) 0 (2 * Real.pi) =
      ENNReal.ofReal (∑ e ∈ P.edgeFinset,
        if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
          gauge C (P.edgeQ e - P.edgeP e)
        else 0) := by
  let γ := polarShadowCurve P.carrier w.1 e1 e2
  have hSigma := P.shadowBoundary_eq_biUnion_shadowEdges hw horth hγ_cont hγ_img hγ_mem
  have hpi_inj := P.piW_injOn_shadowBoundary hw
  have hsb_eq := shadowBoundary_eq_frontier_inter_preimage P.carrier_isConvexBody w
  have hEw_ne : (P.shadowEdges w).Nonempty := by
    have h0 := (hγ_mem 0).1
    rw [hSigma] at h0
    rcases mem_iUnion₂.mp h0 with ⟨e, he, _⟩
    exact ⟨e, he⟩
  have hedge_data : ∀ e ∈ P.shadowEdges w,
      ∃ (a b : R3) (α Δ : ℝ),
        0 < Δ ∧ Δ < Real.pi ∧
        segment ℝ a b = P.edgeSegment e.1 e.2 ∧
        openSegment ℝ a b = openSegment ℝ (P.edgeP e) (P.edgeQ e) ∧
        gauge C (b - a) = gauge C (P.edgeQ e - P.edgeP e) ∧
        0 < ‖piW w.1 a‖ ∧ 0 < ‖piW w.1 b‖ ∧
        piW w.1 a = ‖piW w.1 a‖ • uVec e1 e2 α ∧
        piW w.1 b = ‖piW w.1 b‖ • uVec e1 e2 (α + Δ) := by
    intro e he
    have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
    have hli := P.piW_edge_linIndep hw he
    have hcr_ne : cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e)) ≠ 0 :=
      cross2D_ne_zero_of_linIndep horth hli
    let a : R3 := if 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      then P.edgeP e else P.edgeQ e
    let b : R3 := if 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      then P.edgeQ e else P.edgeP e
    have hcr_pos : 0 < cross2D e1 e2 (piW w.1 a) (piW w.1 b) := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos]
      · simp only [a, b, ite_eq_right hpos]
        rw [cross2D_swap]
        exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hcr_ne)
    have hseg : segment ℝ a b = P.edgeSegment e.1 e.2 := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos, P.edgeSegment_eq_segment he_edge]
      · simp [a, b, hpos, segment_symm, P.edgeSegment_eq_segment he_edge]
    have hopen : openSegment ℝ a b = openSegment ℝ (P.edgeP e) (P.edgeQ e) := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos]
      · simp [a, b, hpos, openSegment_symm]
    have hgauge : gauge C (b - a) = gauge C (P.edgeQ e - P.edgeP e) := by
      by_cases hpos : 0 < cross2D e1 e2 (piW w.1 (P.edgeP e)) (piW w.1 (P.edgeQ e))
      · simp [a, b, hpos]
      · simp only [a, b, ite_eq_right hpos]
        rw [← neg_sub (P.edgeQ e) (P.edgeP e), hg_sym]
    have ha0 : piW w.1 a ≠ 0 := fun h0 => by simp [h0, cross2D] at hcr_pos
    have hb0 : piW w.1 b ≠ 0 := fun h0 => by simp [h0, cross2D] at hcr_pos
    obtain ⟨α, hα⟩ := polytope_exists_angle_of_ne_zero horth ha0
    obtain ⟨β₀, hβ₀⟩ := polytope_exists_angle_of_ne_zero horth hb0
    have hpi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊(β₀ - α) / (2 * Real.pi)⌋
    let Δ : ℝ := β₀ - α - k * (2 * Real.pi)
    have hΔ0_ge : 0 ≤ Δ := by
      have := (le_div_iff₀ hpi).mp (Int.floor_le ((β₀ - α) / (2 * Real.pi)))
      linarith
    have hΔ2pi : Δ < 2 * Real.pi := by
      have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((β₀ - α) / (2 * Real.pi)))
      linarith
    have hβ : piW w.1 b = ‖piW w.1 b‖ • uVec e1 e2 (α + Δ) := by
      have : β₀ = (α + Δ) + k * (2 * Real.pi) := by simp [Δ]; ring
      conv_lhs => rw [hβ₀]
      rw [this, polytope_uVec_add_int_mul_two_pi]
    have hsinΔ : 0 < Real.sin Δ := by
      rw [hα, hβ, cross2D_smul_left, cross2D_smul_right, cross2D_uVec horth] at hcr_pos
      have : α + Δ - α = Δ := by ring
      rw [this] at hcr_pos
      have hna : 0 < ‖piW w.1 a‖ := norm_pos_iff.mpr ha0
      have hnb : 0 < ‖piW w.1 b‖ := norm_pos_iff.mpr hb0
      nlinarith [mul_pos hna hnb]
    have hΔ0 : 0 < Δ :=
      lt_of_le_of_ne hΔ0_ge
        (fun h0 => by rw [← h0, Real.sin_zero] at hsinΔ; exact lt_irrefl 0 hsinΔ)
    have hΔpi : Δ < Real.pi := by
      by_contra hge; push Not at hge
      have hnonpos : Real.sin Δ ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Δ - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      linarith
    exact ⟨a, b, α, Δ, hΔ0, hΔpi, hseg, hopen, hgauge, norm_pos_iff.mpr ha0,
      norm_pos_iff.mpr hb0, hα, hβ⟩
  choose af bf αf Δf hΔ0 hΔpi hseg hopen hgauge hna hnb hα hβ using
    fun (e : P.shadowEdges w) => hedge_data e.1 e.2
  rcases hEw_ne with ⟨e₀_raw, he₀_raw⟩
  let e₀ : P.shadowEdges w := ⟨e₀_raw, he₀_raw⟩
  let θ₀ : ℝ := αf e₀
  have hpi : 0 < 2 * Real.pi := by positivity
  let l : P.shadowEdges w → ℝ := fun e =>
    αf e - (⌊(αf e - θ₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi)
  let r : P.shadowEdges w → ℝ := fun e => l e + Δf e
  have hl_ge : ∀ e, θ₀ ≤ l e := fun e => by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((αf e - θ₀) / (2 * Real.pi)))
    dsimp only [l]; linarith
  have hl_lt : ∀ e, l e < θ₀ + 2 * Real.pi := fun e => by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((αf e - θ₀) / (2 * Real.pi)))
    dsimp only [l]; linarith
  have hu_l : ∀ e θ, uVec e1 e2 (l e + θ) = uVec e1 e2 (αf e + θ) := fun e θ => by
    have heq : αf e + θ = (l e + θ) + (⌊(αf e - θ₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      simp [l]; ring
    rw [heq, polytope_uVec_add_int_mul_two_pi]
  have hγ_edge : ∀ e : P.shadowEdges w,
      ∃ s : ℝ → ℝ, s 0 = 0 ∧ s (Δf e) = 1 ∧ MonotoneOn s (Set.Icc 0 (Δf e)) ∧
        (∀ φ ∈ Set.Icc 0 (Δf e), γ (l e + φ) = af e + s φ • (bf e - af e)) ∧
        (∀ φ ∈ Set.Ioo 0 (Δf e), γ (l e + φ) ∈ openSegment ℝ (P.edgeP e.1) (P.edgeQ e.1)) := by
    intro e
    have hα_l : piW w.1 (af e) = ‖piW w.1 (af e)‖ • uVec e1 e2 (l e) := by
      have := hu_l e 0; rw [add_zero, add_zero] at this; rw [this]; exact hα e
    have hβ_l : piW w.1 (bf e) = ‖piW w.1 (bf e)‖ • uVec e1 e2 (l e + Δf e) := by
      rw [hu_l e (Δf e)]; exact hβ e
    have hparam := oriented_segment_ray_param horth (hna e) (hnb e) (hΔ0 e) (hΔpi e) hα_l hβ_l
    rcases hparam with ⟨hs0, hsΔ, hs_mono, hs_Icc, hs_Ioo, hray⟩
    let s : ℝ → ℝ := fun φ =>
      (‖piW w.1 (af e)‖ * Real.sin φ) /
        (‖piW w.1 (af e)‖ * Real.sin φ + ‖piW w.1 (bf e)‖ * Real.sin (Δf e - φ))
    refine ⟨s, hs0, hsΔ, hs_mono, ?_, ?_⟩
    · intro φ hφ
      obtain ⟨c, hc_pos, hray_eq⟩ := hray φ hφ
      let x : R3 := (1 - s φ) • af e + s φ • bf e
      have hx_seg : x ∈ P.edgeSegment e.1.1 e.1.2 := by
        rw [← hseg e]
        exact ⟨1 - s φ, s φ, by linarith [(hs_Icc φ hφ).2], (hs_Icc φ hφ).1, by ring, rfl⟩
      have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 :=
        P.edgeSegment_subset_shadowBoundary e.2 hx_seg
      have hx_frD : piW w.1 x ∈ frontier (piW w.1 '' P.carrier) := by
        have htmp := hx_Sigma; rw [hsb_eq] at htmp; exact htmp.2
      have hpi_x : piW w.1 x = c • uVec e1 e2 (l e + φ) := by
        simp only [x, map_add, map_smul]; exact hray_eq
      have hproj := P.polarShadowProj_eq_of_mem_frontier w hx_frD hc_pos hpi_x
      have hγ_eq : γ (l e + φ) = x :=
        hpi_inj (hγ_mem (l e + φ)).1 hx_Sigma ((hγ_mem (l e + φ)).2.trans hproj)
      rw [hγ_eq]
      simp only [x]; module
    · intro φ hφ
      have hφ' := Ioo_subset_Icc_self hφ
      obtain ⟨c, hc_pos, hray_eq⟩ := hray φ hφ'
      let x : R3 := (1 - s φ) • af e + s φ • bf e
      have hx_open : x ∈ openSegment ℝ (P.edgeP e.1) (P.edgeQ e.1) := by
        rw [← hopen e]
        exact ⟨1 - s φ, s φ, by linarith [(hs_Ioo φ hφ).2], (hs_Ioo φ hφ).1, by ring, rfl⟩
      have hx_seg : x ∈ P.edgeSegment e.1.1 e.1.2 := by
        rw [← hseg e]; exact openSegment_subset_segment ℝ _ _ (hopen e ▸ hx_open)
      have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 :=
        P.edgeSegment_subset_shadowBoundary e.2 hx_seg
      have hx_frD : piW w.1 x ∈ frontier (piW w.1 '' P.carrier) := by
        have htmp := hx_Sigma; rw [hsb_eq] at htmp; exact htmp.2
      have hpi_x : piW w.1 x = c • uVec e1 e2 (l e + φ) := by
        simp only [x, map_add, map_smul]; exact hray_eq
      have hproj := P.polarShadowProj_eq_of_mem_frontier w hx_frD hc_pos hpi_x
      have hγ_eq : γ (l e + φ) = x :=
        hpi_inj (hγ_mem (l e + φ)).1 hx_Sigma ((hγ_mem (l e + φ)).2.trans hproj)
      rwa [hγ_eq]
  have hl_e0 : l e₀ = θ₀ := by simp [l, θ₀]
  have hγ_θ₀ : γ θ₀ = af e₀ := by
    rcases hγ_edge e₀ with ⟨s, hs0, _, _, hγ_s, _⟩
    have := hγ_s 0 (left_mem_Icc.mpr (hΔ0 e₀).le)
    rw [hl_e0, add_zero, hs0, zero_smul, add_zero] at this
    exact this
  have hr_le : ∀ e : P.shadowEdges w, r e ≤ θ₀ + 2 * Real.pi := by
    intro e
    by_contra hgt; push Not at hgt
    let φ : ℝ := θ₀ + 2 * Real.pi - l e
    have hφ : φ ∈ Set.Ioo 0 (Δf e) := ⟨by linarith [hl_lt e], by simp [φ, r] at hgt ⊢; linarith⟩
    rcases hγ_edge e with ⟨_, _, _, _, _, hγ_open⟩
    have hopen_mem := hγ_open φ hφ
    have hle_eq : l e + φ = θ₀ + 2 * Real.pi := by simp [φ]
    have hper : γ (θ₀ + 2 * Real.pi) = γ θ₀ :=
      polytope_polarShadowCurve_periodic P.carrier w.1 e1 e2 θ₀
    rw [hle_eq, hper, hγ_θ₀] at hopen_mem
    have he_edge : e.1 ∈ P.edgeFinset := ((P.mem_shadowEdges w e.1).mp e.2).1
    have hact := P.activeSet_eq_pair_of_mem_openSegment he_edge hopen_mem
    have ha0_seg : af e₀ ∈ P.edgeSegment e₀.1.1 e₀.1.2 := hseg e₀ ▸ left_mem_segment ℝ _ _
    have h1 : e₀.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin P.M)) :=
      hact ▸ (P.mem_activeSet _ _).mpr ha0_seg.2.1
    have h2 : e₀.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin P.M)) :=
      hact ▸ (P.mem_activeSet _ _).mpr ha0_seg.2.2
    have hlt0 : e₀.1.1 < e₀.1.2 :=
      ((P.mem_edgeFinset e₀.1).mp ((P.mem_shadowEdges w e₀.1).mp e₀.2).1).1
    have hlte : e.1.1 < e.1.2 := ((P.mem_edgeFinset e.1).mp he_edge).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hee0 : e = e₀ := by
      apply Subtype.ext; apply Prod.ext
      · rcases h1 with h | h
        · exact h.symm
        · rcases h2 with h' | h' <;> omega
      · rcases h2 with h | h
        · rcases h1 with h' | h' <;> omega
        · exact h.symm
    subst hee0
    rw [← hopen e₀] at hopen_mem
    rcases hopen_mem with ⟨c₁, c₂, _, hc₂, hc12, hcomb⟩
    have h0 : c₂ • (bf e₀ - af e₀) = 0 := by
      have : (c₁ - 1) = -c₂ := by linarith
      calc c₂ • (bf e₀ - af e₀)
          = (-c₂) • af e₀ + c₂ • bf e₀ := by module
        _ = (c₁ - 1) • af e₀ + c₂ • bf e₀ := by rw [this]
        _ = (c₁ • af e₀ + c₂ • bf e₀) - af e₀ := by module
        _ = 0 := sub_eq_zero.mpr hcomb
    have hba0 : bf e₀ - af e₀ = 0 := (smul_eq_zero.mp h0).resolve_left hc₂.ne'
    have hne : af e₀ ≠ bf e₀ := by
      intro heq
      have hseg0 := hseg e₀
      rw [heq, segment_same] at hseg0
      have hp := hseg0 ▸ P.edgeP_mem_edgeSegment he_edge
      have hq := hseg0 ▸ P.edgeQ_mem_edgeSegment he_edge
      rw [Set.mem_singleton_iff] at hp hq
      exact P.edgeP_ne_edgeQ he_edge (hp.trans hq.symm)
    exact hne (sub_eq_zero.mp hba0).symm
  have hdisj : ∀ e₁ ∈ (Finset.univ : Finset (P.shadowEdges w)),
      ∀ e₂ ∈ (Finset.univ : Finset (P.shadowEdges w)), e₁ ≠ e₂ →
      Disjoint (Set.Ioo (l e₁) (r e₁)) (Set.Ioo (l e₂) (r e₂)) := by
    intro e₁ _ e₂ _ hne
    rw [Set.disjoint_left]
    intro θ hθ₁ hθ₂
    rcases hγ_edge e₁ with ⟨_, _, _, _, _, hopen₁⟩
    rcases hγ_edge e₂ with ⟨_, _, _, _, _, hopen₂⟩
    have h1 := hopen₁ (θ - l e₁) ⟨by linarith [hθ₁.1], by simp [r] at hθ₁; linarith [hθ₁.2]⟩
    have h2 := hopen₂ (θ - l e₂) ⟨by linarith [hθ₂.1], by simp [r] at hθ₂; linarith [hθ₂.2]⟩
    rw [add_sub_cancel] at h1 h2
    have hdisj_seg := P.openSegment_disjoint
      ((P.mem_shadowEdges w e₁.1).mp e₁.2).1 ((P.mem_shadowEdges w e₂.1).mp e₂.2).1
      (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdisj_seg h1 h2
  have hcov : ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) =
      Set.Icc θ₀ (θ₀ + 2 * Real.pi) := by
    apply Set.Subset.antisymm
    · intro θ hθ
      rcases mem_iUnion₂.mp hθ with ⟨e, _, hθe⟩
      exact ⟨(hl_ge e).trans hθe.1, hθe.2.trans (hr_le e)⟩
    · intro θ hθ
      have hcov_ioo : ∀ θ' ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi),
          θ' ∈ ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) := by
        intro θ' hθ'
        have hmemSigma := (hγ_mem θ').1
        rw [hSigma] at hmemSigma
        rcases mem_iUnion₂.mp hmemSigma with ⟨e_raw, he_raw, hxe⟩
        let e : P.shadowEdges w := ⟨e_raw, he_raw⟩
        have hproj_seg : piW w.1 (γ θ') ∈ segment ℝ (piW w.1 (af e)) (piW w.1 (bf e)) := by
          rw [← hseg e] at hxe
          rcases hxe with ⟨c₁, c₂, hc₁, hc₂, hc12, hx⟩
          exact ⟨c₁, c₂, hc₁, hc₂, hc12, by rw [← map_smul, ← map_smul, ← map_add, hx]⟩
        have hα_l : piW w.1 (af e) = ‖piW w.1 (af e)‖ • uVec e1 e2 (l e) := by
          have := hu_l e 0; rw [add_zero, add_zero] at this; rw [this]; exact hα e
        have hβ_l : piW w.1 (bf e) = ‖piW w.1 (bf e)‖ • uVec e1 e2 (l e + Δf e) := by
          rw [hu_l e (Δf e)]; exact hβ e
        obtain ⟨φ, hφ, c, hc_pos, hray⟩ := mem_segment_exists_ray_angle horth (hna e) (hnb e)
          (hΔ0 e) (hΔpi e) hα_l hβ_l hproj_seg
        have hfr_θ' : piW w.1 (γ θ') ∈ frontier (piW w.1 '' P.carrier) := by
          have htmp := (hγ_mem θ').1; rw [hsb_eq] at htmp; exact htmp.2
        have hproj_eq := P.polarShadowProj_eq_of_mem_frontier w hfr_θ' hc_pos hray
        have hproj_same : polarShadowProj P.carrier w.1 e1 e2 (l e + φ) =
            polarShadowProj P.carrier w.1 e1 e2 θ' :=
          hproj_eq.trans (hγ_mem θ').2
        have hdist : |(l e + φ) - θ'| < 2 * Real.pi := by
          rw [abs_lt]
          have h1 : θ₀ ≤ l e + φ := by linarith [hl_ge e, hφ.1]
          have h2 : l e + φ ≤ θ₀ + 2 * Real.pi := by
            have := hr_le e; dsimp only [r] at this; linarith [hφ.2]
          constructor <;> linarith [hθ'.1, hθ'.2]
        have hu1 : uVec e1 e2 (l e + φ) ≠ 0 := fun h0 => by
          have := polytope_norm_uVec horth (l e + φ); rw [h0, norm_zero] at this; norm_num at this
        have hu2 : uVec e1 e2 θ' ≠ 0 := fun h0 => by
          have := polytope_norm_uVec horth θ'; rw [h0, norm_zero] at this; norm_num at this
        have hg1 : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 (l e + φ)))⁻¹ :=
          inv_pos.mpr (P.gauge_piW_pos w hu1)
        have hg2 : 0 < (gauge (piW w.1 '' P.carrier) (uVec e1 e2 θ'))⁻¹ :=
          inv_pos.mpr (P.gauge_piW_pos w hu2)
        have hnorm := congrArg norm hproj_same
        simp only [polarShadowProj, projPlane, norm_smul, Real.norm_of_nonneg hg1.le,
          Real.norm_of_nonneg hg2.le, polytope_norm_uVec horth, mul_one] at hnorm
        have hu_eq : uVec e1 e2 (l e + φ) = uVec e1 e2 θ' := by
          simp only [polarShadowProj, projPlane] at hproj_same
          rw [hnorm] at hproj_same
          exact smul_right_injective (Perp w.1) hg2.ne' hproj_same
        have hθ'_eq : θ' = l e + φ :=
          (polytope_uVec_eq_of_abs_sub_lt horth (by rw [abs_sub_comm]; exact hdist) hu_eq).symm
        exact mem_biUnion (Finset.mem_univ e) ⟨by linarith [hφ.1], by simp [r]; linarith [hφ.2]⟩
      have hcl : IsClosed (⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e)) :=
        (Finset.univ : Finset (P.shadowEdges w)).finite_toSet.isClosed_biUnion
          fun _ _ => isClosed_Icc
      have hsub_cl : closure (Set.Ioo θ₀ (θ₀ + 2 * Real.pi)) ⊆
          ⋃ e ∈ (Finset.univ : Finset (P.shadowEdges w)), Set.Icc (l e) (r e) :=
        closure_minimal hcov_ioo hcl
      rw [closure_Ioo (by linarith)] at hsub_cl
      exact hsub_cl hθ
  have hvar_edge : ∀ e : P.shadowEdges w,
      curveVar C γ (l e) (r e) = ENNReal.ofReal (gauge C (P.edgeQ e.1 - P.edgeP e.1)) := by
    intro e
    rcases hγ_edge e with ⟨s, hs0, hsΔ, hs_mono, hγ_s, _⟩
    let s' : ℝ → ℝ := fun θ => s (θ - l e)
    have hγ' : ∀ θ ∈ Set.Icc (l e) (r e), γ θ = af e + s' θ • (bf e - af e) := by
      intro θ hθ
      have hφ : θ - l e ∈ Set.Icc 0 (Δf e) :=
        ⟨by linarith [hθ.1], by simp [r] at hθ; linarith [hθ.2]⟩
      have := hγ_s (θ - l e) hφ
      rwa [add_sub_cancel] at this
    have hs'_mono : MonotoneOn s' (Set.Icc (l e) (r e)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ h12
      exact hs_mono ⟨by linarith [hθ₁.1], by simp [r] at hθ₁; linarith [hθ₁.2]⟩
        ⟨by linarith [hθ₂.1], by simp [r] at hθ₂; linarith [hθ₂.2]⟩ (by linarith)
    rw [polytope_curveVar_monotone_segment
      (by simp [r]; linarith [hΔ0 e]) hg_nonneg hg_smul hγ' hs'_mono]
    have hsr : s' (r e) = 1 := by simp [s', r, hsΔ]
    have hsl : s' (l e) = 0 := by simp [s', hs0]
    rw [hsr, hsl, sub_zero, one_mul, hgauge e]
  rw [← polytope_curveVar_periodic_shift
    (polytope_polarShadowCurve_periodic P.carrier w.1 e1 e2) hvar_add θ₀]
  rw [polytope_curveVar_tiling hvar_add Finset.univ.card Finset.univ θ₀ (θ₀ + 2 * Real.pi) rfl
    (by linarith) (fun e _ => ⟨hl_ge e, by simp [r, hΔ0 e], hr_le e⟩) hdisj hcov]
  change ∑ e : P.shadowEdges w, curveVar C γ (l e) (r e) = _
  simp_rw [hvar_edge]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hg_nonneg _]
  congr 1
  rw [Finset.sum_coe_sort (P.shadowEdges w) (fun e => gauge C (P.edgeQ e - P.edgeP e))]
  simp only [IrredundantPolytope.shadowEdges, Finset.sum_filter]

end

end Hadwiger3D

end

/- Background · Polytope · Cauchy2D -/
section

open Set Metric MeasureTheory
open scoped Topology

namespace Hadwiger3D

noncomputable section

private lemma convex_mem_interior_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hDconv : Convex ℝ D) {a b : E} (ha : a ∈ interior D) (hb : b ∈ D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t • a + (1 - t) • b ∈ interior D := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ha ⊢
  rcases ha with ⟨r, hr, hball⟩
  refine ⟨t * r, mul_pos ht0 hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let a' : E := a + t⁻¹ • (z - (t • a + (1 - t) • b))
  have ha' : a' ∈ D := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : a' - a = t⁻¹ • (z - (t • a + (1 - t) • b)) := by simp [a']
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * ‖z - (t • a + (1 - t) • b)‖ < t⁻¹ * (t * r) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = r := by field_simp [ht0.ne']
  have hcomb := hDconv ha' hb ht0.le (show 0 ≤ 1 - t by linarith) (by ring)
  have heq : t • a' + (1 - t) • b = z := by
    simp only [a', smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rwa [heq] at hcomb

lemma polytope_integral_abs_cos_sub (α₀ : ℝ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), |Real.cos (α - α₀)| = 4 := by
  have hper : Function.Periodic (fun α : ℝ => |Real.cos α|) (2 * Real.pi) := fun α => by
    simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun α => |Real.cos α|) α₀]
  have heq_shift : ∫ α in (0 - α₀)..(2 * Real.pi - α₀), |Real.cos α| =
      ∫ α in (0 : ℝ)..(2 * Real.pi), |Real.cos α| := by
    have h1 := hper.intervalIntegral_add_eq (-α₀) 0
    have h2 : -α₀ + 2 * Real.pi = 2 * Real.pi - α₀ := by ring
    simpa [h2] using h1
  rw [heq_shift]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun α => |Real.cos α|) volume a b := fun a b =>
    (Real.continuous_cos.abs).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
    (hint (Real.pi / 2) (2 * Real.pi))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (Real.pi / 2) (3 * Real.pi / 2))
    (hint (3 * Real.pi / 2) (2 * Real.pi))]
  have h1 : ∫ α in (0 : ℝ)..(Real.pi / 2), |Real.cos α| = 1 := by
    have hcongr : ∫ α in (0 : ℝ)..(Real.pi / 2), |Real.cos α| =
        ∫ α in (0 : ℝ)..(Real.pi / 2), Real.cos α := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by positivity)] at hα
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos α| = 2 := by
    have hcongr : ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos α| =
        ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos α := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hα
      have hle : Real.cos α ≤ 0 := by
        have hpos : 0 ≤ Real.cos (α - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2]⟩
        rw [Real.cos_sub_pi] at hpos; linarith
      exact abs_of_nonpos hle
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [h3, Real.sin_pi_div_two]; norm_num
  have h3 : ∫ α in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos α| = 1 := by
    have hcongr : ∫ α in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos α| =
        ∫ α in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos α := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hα
      have hge : 0 ≤ Real.cos α := by
        have hpos : 0 ≤ Real.cos (α - 2 * Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2, Real.pi_pos]⟩
        rwa [Real.cos_sub_two_pi] at hpos
      exact abs_of_nonneg hge
    rw [hcongr, integral_cos, Real.sin_two_pi]
    have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs3]; norm_num
  linarith

private lemma intervalIntegral_indicator_Ioo {a b lo hi : ℝ}
    (halo : a ≤ lo) (hlohi : lo ≤ hi) (hhib : hi ≤ b) :
    ∫ t in a..b, (Set.Ioo lo hi).indicator (fun _ => (1 : ℝ)) t = hi - lo := by
  have hab : a ≤ b := halo.trans (hlohi.trans hhib)
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Set.Ioo lo hi ∩ Set.Ioc a b = Set.Ioo lo hi := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc, and_iff_left_iff_imp]
    intro ht; exact ⟨lt_of_le_of_lt halo ht.1, ht.2.le.trans hhib⟩
  rw [hinter, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le hlohi]

private lemma slice_frontier_card_two {w : S2} {D : Set (Perp w.1)}
    (hDcomp : IsCompact D) (hDconv : Convex ℝ D)
    {u u' : Perp w.1} (horth_u : IsOrthonormalPair u u')
    {q : Perp w.1} (hq_int : q ∈ interior D) {t : ℝ} (hq_t : inner ℝ q u = t) :
    ∃ z₁ z₂ : Perp w.1, z₁ ≠ z₂ ∧
      ∀ z : Perp w.1, (z ∈ frontier D ∧ inner ℝ z u = t) ↔ (z = z₁ ∨ z = z₂) := by
  have hu'_norm : ‖u'‖ = 1 := horth_u.2.1
  have hu'_orth : inner ℝ u u' = 0 := horth_u.2.2
  have hu'u_orth : inner ℝ u' u = 0 := by rw [real_inner_comm]; exact hu'_orth
  let S : Set ℝ := {s : ℝ | q + s • u' ∈ D}
  have hSclosed : IsClosed S :=
    hDcomp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hSbdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := hDcomp.isBounded.subset_closedBall q
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun s hs => ?_⟩
    have h1 := hR hs
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu'_norm, mul_one,
      Real.norm_eq_abs] at h1
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
  have h0S : (0 : ℝ) ∈ S := by simpa [S] using interior_subset hq_int
  let sMin : ℝ := sInf S
  let sMax : ℝ := sSup S
  have hsMin_mem : sMin ∈ S := hSclosed.csInf_mem ⟨0, h0S⟩ hScomp.bddBelow
  have hsMax_mem : sMax ∈ S := hSclosed.csSup_mem ⟨0, h0S⟩ hScomp.bddAbove
  have h0_nbhd : ∃ δ : ℝ, 0 < δ ∧ (-δ) ∈ S ∧ δ ∈ S := by
    have hq' := hq_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq'
    rcases hq' with ⟨r, hr, hball⟩
    refine ⟨r / 2, by linarith, hball ?_, hball ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu'_norm, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu'_norm, mul_one,
        Real.norm_of_nonneg (by linarith)]; linarith
  rcases h0_nbhd with ⟨δ, hδ, hnegδ, hposδ⟩
  have hsMin_neg : sMin < 0 := lt_of_le_of_lt (csInf_le hScomp.bddBelow hnegδ) (by linarith)
  have hsMax_pos : 0 < sMax := lt_of_lt_of_le hδ (le_csSup hScomp.bddAbove hposδ)
  refine ⟨q + sMin • u', q + sMax • u', ?_, ?_⟩
  · intro heq
    have h0 : (sMax - sMin) • u' = 0 := by
      have := sub_eq_zero.mpr heq.symm
      calc (sMax - sMin) • u' = (q + sMax • u') - (q + sMin • u') := by module
        _ = 0 := this
    rcases smul_eq_zero.mp h0 with h1 | h1
    · linarith
    · rw [h1, norm_zero] at hu'_norm; norm_num at hu'_norm
  · intro z
    constructor
    · rintro ⟨hz_fr, hzu⟩
      have hzD : z ∈ D := by have := hz_fr.1; rwa [hDcomp.isClosed.closure_eq] at this
      have hz_eq : z = q + inner ℝ (z - q) u' • u' := by
        have hexp := polytope_perp_expand horth_u (z - q)
        have h0 : inner ℝ (z - q) u = 0 := by rw [inner_sub_left, hzu, hq_t, sub_self]
        rw [h0, zero_smul, zero_add] at hexp
        exact eq_add_of_sub_eq' hexp
      set s : ℝ := inner ℝ (z - q) u'
      have hsS : s ∈ S := by change q + s • u' ∈ D; rwa [← hz_eq]
      have hs_lo : sMin ≤ s := csInf_le hScomp.bddBelow hsS
      have hs_hi : s ≤ sMax := le_csSup hScomp.bddAbove hsS
      by_contra hnot
      push Not at hnot
      have hs_gt : sMin < s := lt_of_le_of_ne hs_lo (fun h => hnot.1 (by rw [hz_eq, h]))
      have hs_lt : s < sMax := lt_of_le_of_ne hs_hi (fun h => hnot.2 (by rw [hz_eq, h]))
      have hz_int : z ∈ interior D := by
        rcases lt_trichotomy s 0 with hsneg | hs0 | hspos
        · have hcomb : z = (1 - s / sMin) • q + (1 - (1 - s / sMin)) • (q + sMin • u') := by
            rw [hz_eq]
            have hmul : (s / sMin) * sMin = s := div_mul_cancel₀ s hsMin_neg.ne
            calc q + s • u'
                = q + ((s / sMin) * sMin) • u' := by rw [hmul]
              _ = (1 - s / sMin) • q + (1 - (1 - s / sMin)) • (q + sMin • u') := by module
          rw [hcomb]
          have hfrac_pos : 0 < s / sMin := div_pos_of_neg_of_neg hsneg hsMin_neg
          have hfrac_lt : s / sMin < 1 := (div_lt_one_of_neg hsMin_neg).mpr hs_gt
          exact convex_mem_interior_comb hDconv hq_int hsMin_mem (by linarith) (by linarith)
        · rw [hz_eq, hs0, zero_smul, add_zero]; exact hq_int
        · have hcomb : z = (1 - s / sMax) • q + (1 - (1 - s / sMax)) • (q + sMax • u') := by
            rw [hz_eq]
            have hmul : (s / sMax) * sMax = s := div_mul_cancel₀ s hsMax_pos.ne'
            calc q + s • u'
                = q + ((s / sMax) * sMax) • u' := by rw [hmul]
              _ = (1 - s / sMax) • q + (1 - (1 - s / sMax)) • (q + sMax • u') := by module
          rw [hcomb]
          have hfrac_pos : 0 < s / sMax := div_pos hspos hsMax_pos
          have hfrac_lt : s / sMax < 1 := (div_lt_one hsMax_pos).mpr hs_lt
          exact convex_mem_interior_comb hDconv hq_int hsMax_mem (by linarith) (by linarith)
      exact hz_fr.2 hz_int
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · rw [frontier, hDcomp.isClosed.closure_eq]
          refine ⟨hsMin_mem, fun hint => ?_⟩
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
          rcases hint with ⟨r, hr, hball⟩
          have hmem : sMin - r / 2 ∈ S := by
            change q + (sMin - r / 2) • u' ∈ D
            apply hball
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : (q + (sMin - r / 2) • u') - (q + sMin • u') = (-(r / 2)) • u' := by module
            rw [hsub, norm_smul, hu'_norm, mul_one, Real.norm_eq_abs, abs_neg,
              abs_of_pos (by linarith)]; linarith
          linarith [csInf_le hScomp.bddBelow hmem]
        · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hq_t, hu'u_orth, mul_zero,
            add_zero]
      · refine ⟨?_, ?_⟩
        · rw [frontier, hDcomp.isClosed.closure_eq]
          refine ⟨hsMax_mem, fun hint => ?_⟩
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
          rcases hint with ⟨r, hr, hball⟩
          have hmem : sMax + r / 2 ∈ S := by
            change q + (sMax + r / 2) • u' ∈ D
            apply hball
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : (q + (sMax + r / 2) • u') - (q + sMax • u') = (r / 2) • u' := by module
            rw [hsub, norm_smul, hu'_norm, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
          linarith [le_csSup hScomp.bddAbove hmem]
        · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hq_t, hu'u_orth, mul_zero,
            add_zero]

lemma polytope_proj_sum_along_dir (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.genDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hSigma : shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2)
    (u : Perp w.1) (hu : ‖u‖ = 1) :
    ∑ e ∈ P.shadowEdges w, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) u| =
      2 * (supportFn P.carrier (u : R3) + supportFn P.carrier (-(u : R3))) := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have hDconv : Convex ℝ D := P.carrier_isConvexBody.2.1.linear_image (piW w.1).toLinearMap
  have h0int : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  have hPcomp : IsCompact P.carrier := P.compact
  have hPne : P.carrier.Nonempty := ⟨0, interior_subset P.zero_mem_interior⟩
  have hsb_eq := shadowBoundary_eq_frontier_inter_preimage P.carrier_isConvexBody w
  have hpi_inner : ∀ y : R3, inner ℝ (piW w.1 y) u = inner ℝ y (u : R3) := fun y => by
    rw [real_inner_comm, inner_perp_piW, real_inner_comm]
  let b : ℝ := supportFn P.carrier (u : R3)
  let a : ℝ := -supportFn P.carrier (-(u : R3))
  obtain ⟨x_max, hx_maxP, hx_max_eq⟩ : ∃ x ∈ P.carrier, inner ℝ x (u : R3) = b :=
    exists_mem_supportFn_eq hPcomp hPne (u : R3)
  obtain ⟨x_min, hx_minP, hx_min_eq⟩ : ∃ x ∈ P.carrier, inner ℝ x (u : R3) = a := by
    obtain ⟨x, hx, hx_eq⟩ := exists_mem_supportFn_eq hPcomp hPne (-(u : R3))
    rw [inner_neg_right] at hx_eq
    exact ⟨x, hx, by dsimp only [a]; linarith⟩
  have hbounds_D : ∀ z ∈ D, a ≤ inner ℝ z u ∧ inner ℝ z u ≤ b := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hpi_inner]
    refine ⟨?_, inner_le_supportFn hPcomp hy (u : R3)⟩
    have h1 := inner_le_supportFn hPcomp hy (-(u : R3))
    rw [inner_neg_right] at h1
    dsimp only [a]; linarith
  have ha_neg : a < 0 := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
    rcases h0int with ⟨r, hr, hball⟩
    have hz : (-(r / 2)) • u ∈ D := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith), hu, mul_one]; linarith)
    have hle := (hbounds_D _ hz).1
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu] at hle
    linarith
  have hb_pos : 0 < b := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
    rcases h0int with ⟨r, hr, hball⟩
    have hz : (r / 2) • u ∈ D := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith),
        hu, mul_one]; linarith)
    have hge := (hbounds_D _ hz).2
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu] at hge
    linarith
  let u' : Perp w.1 := (-inner ℝ u e2) • e1 + (inner ℝ u e1) • e2
  have hu'_orth : inner ℝ u u' = 0 := by
    simp only [u', inner_add_right, inner_smul_right]; ring
  have hu'_norm : ‖u'‖ = 1 := by
    have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact horth.2.2
    have hsq : ‖u'‖ ^ 2 = 1 := by
      rw [polytope_norm_sq_perp_expand horth u']
      have h1 : inner ℝ u' e1 = -inner ℝ u e2 := by
        simp [u', inner_add_left, inner_smul_left, horth.1, h21]
      have h2 : inner ℝ u' e2 = inner ℝ u e1 := by
        simp [u', inner_add_left, inner_smul_left, horth.2.1, horth.2.2]
      rw [h1, h2]
      have hu_sq := polytope_norm_sq_perp_expand horth u
      rw [hu, one_pow] at hu_sq
      linarith
    nlinarith [norm_nonneg u']
  have horth_u : IsOrthonormalPair u u' := ⟨hu, hu'_norm, hu'_orth⟩
  let tp : Fin P.M × Fin P.M → ℝ := fun e => inner ℝ (piW w.1 (P.edgeP e)) u
  let tq : Fin P.M × Fin P.M → ℝ := fun e => inner ℝ (piW w.1 (P.edgeQ e)) u
  let lo : Fin P.M × Fin P.M → ℝ := fun e => min (tp e) (tq e)
  let hi : Fin P.M × Fin P.M → ℝ := fun e => max (tp e) (tq e)
  have hslice_two : ∀ t ∈ Set.Ioo a b,
      ∃ z₁ z₂ : Perp w.1, z₁ ≠ z₂ ∧
        ∀ z : Perp w.1, (z ∈ frontier D ∧ inner ℝ z u = t) ↔ (z = z₁ ∨ z = z₂) := by
    intro t ht
    have hqt : ∃ q : Perp w.1, q ∈ interior D ∧ inner ℝ q u = t := by
      rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · refine ⟨(t / a) • piW w.1 x_min, ?_, ?_⟩
        · exact polytope_convex_smul_mem_interior hDconv h0int ⟨x_min, hx_minP, rfl⟩
            (div_nonneg_of_nonpos hneg.le ha_neg.le)
            ((div_lt_one_of_neg ha_neg).mpr ht.1)
        · rw [inner_smul_left, RCLike.conj_to_real, hpi_inner, hx_min_eq]
          exact div_mul_cancel₀ t ha_neg.ne
      · exact ⟨0, h0int, inner_zero_left u⟩
      · refine ⟨(t / b) • piW w.1 x_max, ?_, ?_⟩
        · exact polytope_convex_smul_mem_interior hDconv h0int ⟨x_max, hx_maxP, rfl⟩
            (div_nonneg hpos.le hb_pos.le)
            ((div_lt_one hb_pos).mpr ht.2)
        · rw [inner_smul_left, RCLike.conj_to_real, hpi_inner, hx_max_eq]
          exact div_mul_cancel₀ t hb_pos.ne'
    rcases hqt with ⟨q, hq_int, hq_t⟩
    exact slice_frontier_card_two hDcomp hDconv horth_u hq_int hq_t
  let B : Finset ℝ := (P.shadowEdges w).biUnion fun e => {tp e, tq e}
  have hsum_two : ∀ t ∈ Set.Ioo a b, t ∉ (B : Set ℝ) →
      ∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t = 2 := by
    intro t ht htB
    obtain ⟨z₁, z₂, hz12, hslice⟩ := hslice_two t ht
    let F : Finset (Fin P.M × Fin P.M) :=
      (P.shadowEdges w).filter (fun e => t ∈ Set.Ioo (lo e) (hi e))
    have hsum_eq_card :
        ∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t =
          (F.card : ℝ) := by
      simp only [Set.indicator_apply, F, Finset.sum_boole]
    rw [hsum_eq_card]
    let φ : Fin P.M × Fin P.M → Perp w.1 := fun e =>
      (1 - (t - tp e) / (tq e - tp e)) • piW w.1 (P.edgeP e) +
      ((t - tp e) / (tq e - tp e)) • piW w.1 (P.edgeQ e)
    have hlam : ∀ e ∈ F, let μ := (t - tp e) / (tq e - tp e); 0 < μ ∧ μ < 1 := by
      intro e he
      have hmem := (Finset.mem_filter.mp he).2
      dsimp only [lo, hi] at hmem
      rcases lt_or_gt_of_ne (show tp e ≠ tq e by
        intro heq; rw [heq, min_self, max_self] at hmem; linarith [hmem.1, hmem.2]) with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hmem
        exact ⟨div_pos (by linarith [hmem.1]) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith [hmem.2])⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hmem
        exact ⟨div_pos_of_neg_of_neg (by linarith [hmem.2]) (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith [hmem.1])⟩
    have hcard_eq : F.card = ({z₁, z₂} : Finset (Perp w.1)).card := by
      refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
      · intro e he
        have heEw : e ∈ P.shadowEdges w := (Finset.mem_filter.mp he).1
        have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp heEw).1
        obtain ⟨hμ0, hμ1⟩ := hlam e he
        set μ : ℝ := (t - tp e) / (tq e - tp e)
        let x : R3 := (1 - μ) • P.edgeP e + μ • P.edgeQ e
        have hx_open : x ∈ openSegment ℝ (P.edgeP e) (P.edgeQ e) :=
          ⟨1 - μ, μ, by linarith, hμ0, by ring, rfl⟩
        have hx_seg : x ∈ P.edgeSegment e.1 e.2 := by
          rw [P.edgeSegment_eq_segment he_edge]; exact openSegment_subset_segment ℝ _ _ hx_open
        have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 :=
          P.edgeSegment_subset_shadowBoundary heEw hx_seg
        have hx_frD : piW w.1 x ∈ frontier D := by
          have htmp := hx_Sigma; rw [hsb_eq] at htmp; exact htmp.2
        have hpi_x : piW w.1 x = φ e := by simp only [x, φ, map_add, map_smul, μ]
        have hfr : φ e ∈ frontier D := by rwa [← hpi_x]
        have hinner : inner ℝ (φ e) u = t := by
          have hne : tq e - tp e ≠ 0 := by
            intro h0
            have hmem := (Finset.mem_filter.mp he).2
            have heq : tp e = tq e := by linarith
            simp only [lo, hi, heq, min_self, max_self] at hmem
            linarith [hmem.1, hmem.2]
          simp only [φ, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          change (1 - (t - tp e) / (tq e - tp e)) * tp e + ((t - tp e) / (tq e - tp e)) * tq e = t
          field_simp [hne]; ring
        have hor := (hslice (φ e)).mp ⟨hfr, hinner⟩
        simpa [Finset.mem_insert, Finset.mem_singleton] using hor
      · intro e₁ he₁ e₂ he₂ heq
        have he₁Ew : e₁ ∈ P.shadowEdges w := (Finset.mem_filter.mp he₁).1
        have he₂Ew : e₂ ∈ P.shadowEdges w := (Finset.mem_filter.mp he₂).1
        have he₁_edge := ((P.mem_shadowEdges w e₁).mp he₁Ew).1
        have he₂_edge := ((P.mem_shadowEdges w e₂).mp he₂Ew).1
        obtain ⟨hμ₁0, hμ₁1⟩ := hlam e₁ he₁
        obtain ⟨hμ₂0, hμ₂1⟩ := hlam e₂ he₂
        let x₁ : R3 := (1 - (t - tp e₁) / (tq e₁ - tp e₁)) • P.edgeP e₁ +
          ((t - tp e₁) / (tq e₁ - tp e₁)) • P.edgeQ e₁
        let x₂ : R3 := (1 - (t - tp e₂) / (tq e₂ - tp e₂)) • P.edgeP e₂ +
          ((t - tp e₂) / (tq e₂ - tp e₂)) • P.edgeQ e₂
        have hx₁_open : x₁ ∈ openSegment ℝ (P.edgeP e₁) (P.edgeQ e₁) :=
          ⟨_, _, by linarith, hμ₁0, by ring, rfl⟩
        have hx₂_open : x₂ ∈ openSegment ℝ (P.edgeP e₂) (P.edgeQ e₂) :=
          ⟨_, _, by linarith, hμ₂0, by ring, rfl⟩
        have hx₁_Sigma : x₁ ∈ shadowBoundary P.carrier w.1 :=
          P.edgeSegment_subset_shadowBoundary he₁Ew
            (P.edgeSegment_eq_segment he₁_edge ▸ openSegment_subset_segment ℝ _ _ hx₁_open)
        have hx₂_Sigma : x₂ ∈ shadowBoundary P.carrier w.1 :=
          P.edgeSegment_subset_shadowBoundary he₂Ew
            (P.edgeSegment_eq_segment he₂_edge ▸ openSegment_subset_segment ℝ _ _ hx₂_open)
        have hpi_eq : piW w.1 x₁ = piW w.1 x₂ := by
          have h1 : piW w.1 x₁ = φ e₁ := by simp [x₁, φ, map_add, map_smul]
          have h2 : piW w.1 x₂ = φ e₂ := by simp [x₂, φ, map_add, map_smul]
          rw [h1, h2]; exact heq
        have hx12 : x₁ = x₂ := P.piW_injOn_shadowBoundary hw hx₁_Sigma hx₂_Sigma hpi_eq
        by_contra hne
        exact Set.disjoint_left.mp (P.openSegment_disjoint he₁_edge he₂_edge hne)
          hx₁_open (hx12 ▸ hx₂_open)
      · intro z hz
        have hzor : z = z₁ ∨ z = z₂ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hz
        obtain ⟨hz_fr, hzu⟩ := (hslice z).mpr hzor
        have hzD : z ∈ D := by have := hz_fr.1; rwa [hDcomp.isClosed.closure_eq] at this
        rcases hzD with ⟨x, hxP, rfl⟩
        have hx_fr : x ∈ frontier P.carrier := by
          have hcl : IsClosed P.carrier := P.compact.isClosed
          rw [frontier, hcl.closure_eq]
          exact ⟨hxP, fun hint => hz_fr.2 (piW_image_interior_subset w.1 P.carrier ⟨x, hint, rfl⟩)⟩
        have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 := by
          rw [hsb_eq]; exact ⟨hx_fr, hz_fr⟩
        rw [hSigma] at hx_Sigma
        rcases mem_iUnion₂.mp hx_Sigma with ⟨e, heEw, hxe⟩
        have he_edge := ((P.mem_shadowEdges w e).mp heEw).1
        rw [P.edgeSegment_eq_segment he_edge] at hxe
        rcases hxe with ⟨c₁, c₂, hc₁, hc₂, hc12, rfl⟩
        have htp_ne : t ≠ tp e := fun heq => htB (by
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨e, heEw, by simp [heq]⟩)
        have htq_ne : t ≠ tq e := fun heq => htB (by
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨e, heEw, by simp [heq]⟩)
        have ht_comb : t = c₁ * tp e + c₂ * tq e := by
          have h1 := hzu.symm
          simp only [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h1
          exact h1
        have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc₁ fun h0 => by
          have hc2_1 : c₂ = 1 := by linarith
          rw [← h0, hc2_1, zero_mul, one_mul, zero_add] at ht_comb
          exact htq_ne ht_comb
        have hc2_pos : 0 < c₂ := lt_of_le_of_ne hc₂ fun h0 => by
          have hc1_1 : c₁ = 1 := by linarith
          rw [← h0, hc1_1, one_mul, zero_mul, add_zero] at ht_comb
          exact htp_ne ht_comb
        have hne_pq : tq e - tp e ≠ 0 := by
          intro h0
          have heq : tq e = tp e := by linarith
          rw [heq] at ht_comb
          have : c₁ * tp e + c₂ * tp e = tp e := by
            calc c₁ * tp e + c₂ * tp e = (c₁ + c₂) * tp e := by ring
              _ = tp e := by rw [hc12, one_mul]
          exact htp_ne (ht_comb.trans this)
        have hc2_eq : c₂ = (t - tp e) / (tq e - tp e) := by
          have hc1_eq : c₁ = 1 - c₂ := by linarith
          rw [hc1_eq] at ht_comb
          have : c₂ * (tq e - tp e) = t - tp e := by linarith
          exact eq_div_of_mul_eq hne_pq this
        have ht_ioo : t ∈ Set.Ioo (lo e) (hi e) := by
          dsimp only [lo, hi]
          have h3 : c₁ * tp e + c₂ * tp e = tp e := by linear_combination hc12 * tp e
          have h4 : c₁ * tq e + c₂ * tq e = tq e := by linear_combination hc12 * tq e
          rcases lt_or_gt_of_ne (sub_ne_zero.mp hne_pq).symm with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le]
            have h1 : c₂ * tp e < c₂ * tq e := mul_lt_mul_of_pos_left hlt hc2_pos
            have h2 : c₁ * tp e < c₁ * tq e := mul_lt_mul_of_pos_left hlt hc1_pos
            exact ⟨by linarith, by linarith⟩
          · rw [min_eq_right hgt.le, max_eq_left hgt.le]
            have h1 : c₁ * tq e < c₁ * tp e := mul_lt_mul_of_pos_left hgt hc1_pos
            have h2 : c₂ * tq e < c₂ * tp e := mul_lt_mul_of_pos_left hgt hc2_pos
            exact ⟨by linarith, by linarith⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨heEw, ht_ioo⟩, ?_⟩
        simp only [φ, ← hc2_eq, map_add, map_smul]
        have h1c : 1 - c₂ = c₁ := by linarith
        rw [h1c]
    rw [hcard_eq, Finset.card_pair hz12]
    norm_num
  have hB_null : volume (B : Set ℝ) = 0 := B.finite_toSet.measure_zero volume
  have hae : ∀ᵐ t ∂volume.restrict (Set.uIoc a b),
      (∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t) = 2 := by
    have h1 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ∉ (B : Set ℝ) := by
      rw [ae_iff]; simp only [not_not]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le (Set.uIoc a b) (B : Set ℝ)).trans_eq hB_null)
    have h2 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ≠ b := by
      rw [ae_iff]; simp only [not_not]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le (Set.uIoc a b) {b}).trans_eq (measure_singleton b))
    have h3 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ∈ Set.Ioc a b := by
      rw [Set.uIoc_of_le (by linarith : a ≤ b)]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [h1, h2, h3] with t htB htb htIoc
    exact hsum_two t ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htb⟩ htB
  have hint_eq : ∫ t in a..b,
      (∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t) =
      ∫ t in a..b, (2 : ℝ) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_imp_of_ae_restrict hae] with t ht hmem
      exact ht hmem)
  have hint_ind : ∀ e ∈ P.shadowEdges w,
      IntervalIntegrable ((Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ))) volume a b := by
    intro e _
    have hI : IntegrableOn ((Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)))
        (Set.uIoc a b) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioo
    rwa [intervalIntegrable_iff]
  rw [intervalIntegral.integral_finsetSum hint_ind, intervalIntegral.integral_const, smul_eq_mul]
    at hint_eq
  have hterm : ∀ e ∈ P.shadowEdges w,
      ∫ t in a..b, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t =
        |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) u| := by
    intro e he
    have he_edge := ((P.mem_shadowEdges w e).mp he).1
    have hpD : piW w.1 (P.edgeP e) ∈ D := ⟨P.edgeP e, (P.edgeP_mem_edgeSegment he_edge).1, rfl⟩
    have hqD : piW w.1 (P.edgeQ e) ∈ D := ⟨P.edgeQ e, (P.edgeQ_mem_edgeSegment he_edge).1, rfl⟩
    have hpb := hbounds_D _ hpD
    have hqb := hbounds_D _ hqD
    rw [intervalIntegral_indicator_Ioo (le_min hpb.1 hqb.1) min_le_max (max_le hpb.2 hqb.2)]
    rw [map_sub, inner_sub_left]
    change max (tp e) (tq e) - min (tp e) (tq e) = |tq e - tp e|
    rcases le_total (tp e) (tq e) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
  rw [Finset.sum_congr rfl hterm] at hint_eq
  rw [hint_eq]
  simp only [a, b]; ring

theorem polytope_cauchy_2d_aux (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.genDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hSigma : shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2) :
    ∑ e ∈ P.edgeFinset,
      (if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ else 0) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
  have hPne : P.carrier.Nonempty := ⟨0, interior_subset P.zero_mem_interior⟩
  have hcont_h : Continuous (supportFn P.carrier) := supportFn_continuous P.compact hPne
  have hcont_u : Continuous (fun α : ℝ => (uVec e1 e2 α : R3)) := by
    have : (fun α : ℝ => (uVec e1 e2 α : R3)) =
        fun α : ℝ => Real.cos α • (e1 : R3) + Real.sin α • (e2 : R3) := by
      ext α; simp [uVec]
    rw [this]
    exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
  have hpt : ∀ α : ℝ,
      ∑ e ∈ P.shadowEdges w, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)| =
        2 * (supportFn P.carrier (uVec e1 e2 α : R3) +
          supportFn P.carrier (-(uVec e1 e2 α : R3))) := fun α =>
    polytope_proj_sum_along_dir P hw horth hSigma (uVec e1 e2 α) (polytope_norm_uVec horth α)
  have hint_eq : ∫ α in (0 : ℝ)..(2 * Real.pi),
      (∑ e ∈ P.shadowEdges w, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)|) =
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        2 * (supportFn P.carrier (uVec e1 e2 α : R3) +
          supportFn P.carrier (-(uVec e1 e2 α : R3))) :=
    intervalIntegral.integral_congr fun α _ => hpt α
  have hlhs_int : ∀ e ∈ P.shadowEdges w,
      IntervalIntegrable (fun α => |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)|)
        volume 0 (2 * Real.pi) := fun e _ => by
    have hcont : Continuous (fun α => |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)|) :=
      ((continuous_const.inner ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)))).abs
    exact hcont.intervalIntegrable _ _
  have hlhs_term : ∀ e ∈ P.shadowEdges w,
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)| =
        4 * ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ := by
    intro e he
    have he_edge := ((P.mem_shadowEdges w e).mp he).1
    have hv_ne : piW w.1 (P.edgeQ e - P.edgeP e) ≠ 0 := by
      rw [map_sub]; exact sub_ne_zero.mpr (P.piW_edgeP_ne_edgeQ hw he_edge).symm
    obtain ⟨α₀, hα₀⟩ := polytope_exists_angle_of_ne_zero horth hv_ne
    have hrew : ∀ α : ℝ, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)| =
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ * |Real.cos (α - α₀)| := by
      intro α
      conv_lhs => rw [hα₀]
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (norm_nonneg _)]
      congr 1
      have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact horth.2.2
      have hdot : inner ℝ (uVec e1 e2 α₀) (uVec e1 e2 α) = Real.cos (α - α₀) := by
        simp only [uVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, horth.1, horth.2.1, horth.2.2,
          h21, one_pow, mul_one, mul_zero, add_zero, zero_add, Real.cos_sub]
      rw [hdot]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, polytope_integral_abs_cos_sub α₀]
    ring
  rw [intervalIntegral.integral_finsetSum hlhs_int, Finset.sum_congr rfl hlhs_term,
    ← Finset.mul_sum] at hint_eq
  have hrhs_int1 : IntervalIntegrable (fun α => supportFn P.carrier (uVec e1 e2 α : R3))
      volume 0 (2 * Real.pi) := (hcont_h.comp hcont_u).intervalIntegrable _ _
  have hrhs_int2 : IntervalIntegrable (fun α => supportFn P.carrier (-(uVec e1 e2 α : R3)))
      volume 0 (2 * Real.pi) := (hcont_h.comp hcont_u.neg).intervalIntegrable _ _
  have hneg_eq : ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (-(uVec e1 e2 α : R3)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
    have h1 : ∀ α : ℝ, supportFn P.carrier (-(uVec e1 e2 α : R3)) =
        supportFn P.carrier (uVec e1 e2 (α + Real.pi) : R3) := fun α => by
      congr 1; simp [polytope_uVec_add_pi]
    simp_rw [h1]
    rw [intervalIntegral.integral_comp_add_right
      (fun α => supportFn P.carrier (uVec e1 e2 α : R3)) Real.pi]
    have hper : Function.Periodic (fun α => supportFn P.carrier (uVec e1 e2 α : R3))
      (2 * Real.pi) :=
      fun α => by simp [polytope_uVec_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq Real.pi 0
    have hsum : Real.pi + 2 * Real.pi = 2 * Real.pi + Real.pi := by ring
    simpa [hsum] using hshift
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hrhs_int1 hrhs_int2,
    hneg_eq] at hint_eq
  have hfinal : ∑ e ∈ P.shadowEdges w, ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
    linarith
  simpa only [IrredundantPolytope.shadowEdges, Finset.sum_filter] using hfinal

end

end Hadwiger3D

end

/- Section3 4 PolyhedralCrofton -/
section

open Set Metric Finset Filter MeasureTheory
open scoped Topology ENNReal Pointwise

namespace Hadwiger3D

noncomputable section

theorem lemma_outer_polytope {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : IrredundantPolytope,
      (0 : R3) ∈ interior P.carrier ∧
      K ⊆ P.carrier ∧
      P.carrier ⊆ (1 + ε) • K ∧
      (∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K) := by
  obtain ⟨P, hKP, hPK', hinv⟩ := exists_outer_irredundant_polytope hK h0 hε
  exact ⟨P, P.zero_mem_interior, hKP, hPK', hinv⟩

theorem lemma_great_circle_avg {f : S2 → ℝ} (hf : Continuous f) :
    (∀ (ξ : S2) (e1 e2 : Perp ξ.1) (he : IsOrthonormalPair e1 e2),
      greatCircleAvg f ξ =
        (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 he α)) ∧
    Measurable (greatCircleAvg f) ∧
    Integrable (greatCircleAvg f) σSphere ∧
    ∫ ξ : S2, greatCircleAvg f ξ ∂σSphere = ∫ u : S2, f u ∂σSphere :=
  ⟨fun ξ _ _ he => greatCircleAvg_eq_of_orthonormalPair f ξ he,
   greatCircleAvg_measurable hf,
   greatCircleAvg_integrable hf,
   greatCircleAvg_integral hf⟩

def IrredundantPolytope.doubleWedge (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) : Set S2 :=
  {ξ : S2 | inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0}

def IrredundantPolytope.silhouetteSum (P : IrredundantPolytope) (C : Set R3) (ξ : S2) : ℝ :=
  ∑ e ∈ P.edgeFinset,
    if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
      minkowskiNorm C (P.edgeQ e - P.edgeP e)
    else 0

lemma IrredundantPolytope.doubleWedge_isOpen (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) :
    IsOpen (P.doubleWedge e) :=
  isOpen_lt
    ((continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).mul
      (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))
    continuous_const

lemma IrredundantPolytope.genDirs_compl_measure_zero (P : IrredundantPolytope) :
    σSphere P.genDirsᶜ = 0 := by
  rw [P.genDirs_compl]
  refine measure_iUnion_null fun i => σSphere_greatCircle_eq_zero ?_
  intro h0
  have h1 := P.hn i
  rw [h0, norm_zero] at h1
  norm_num at h1

lemma IrredundantPolytope.genDirs_measure_one (P : IrredundantPolytope) :
    σSphere P.genDirs = 1 := by
  have h := measure_add_measure_compl P.genDirs_isOpen.measurableSet (μ := σSphere)
  rw [P.genDirs_compl_measure_zero, add_zero, measure_univ] at h
  exact h

lemma IrredundantPolytope.silhouetteSum_measurable (P : IrredundantPolytope) (C : Set R3) :
    Measurable (P.silhouetteSum C) := by
  unfold IrredundantPolytope.silhouetteSum
  refine Finset.measurable_sum P.edgeFinset fun e _ => ?_
  exact measurable_const.piecewise (P.doubleWedge_isOpen e).measurableSet measurable_const

lemma IrredundantPolytope.silhouetteSum_nonneg (P : IrredundantPolytope) (C : Set R3) (ξ : S2) :
    0 ≤ P.silhouetteSum C ξ := by
  unfold IrredundantPolytope.silhouetteSum
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs
  · exact gauge_nonneg _
  · exact le_rfl

lemma IrredundantPolytope.silhouetteSum_integrable (P : IrredundantPolytope) (C : Set R3) :
    Integrable (P.silhouetteSum C) σSphere := by
  let M : ℝ := ∑ e ∈ P.edgeFinset, minkowskiNorm C (P.edgeQ e - P.edgeP e)
  refine Integrable.of_bound (P.silhouetteSum_measurable C).aestronglyMeasurable M
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (P.silhouetteSum_nonneg C ξ)]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact le_rfl
  · exact gauge_nonneg _

private lemma image_Icc_of_isSimpleClosedParam {S : Set R3} {γ : ℝ → R3}
    (h : IsSimpleClosedParam S γ 0 (2 * Real.pi)) :
    γ '' Set.Icc 0 (2 * Real.pi) = S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨θ, hθ, rfl⟩
    by_cases h2pi : θ = 2 * Real.pi
    · rw [h2pi, ← h.2.2.1]
      exact h.2.2.2.mapsTo ⟨le_rfl, h.1⟩
    · exact h.2.2.2.mapsTo ⟨hθ.1, lt_of_le_of_ne hθ.2 h2pi⟩
  · intro x hx
    obtain ⟨θ, hθ, rfl⟩ := h.2.2.2.surjOn hx
    exact ⟨θ, Set.Ico_subset_Icc_self hθ, rfl⟩

theorem obs_polyhedral_silhouette (P : IrredundantPolytope) :
    (∀ e ∈ P.edgeFinset, 0 < P.dihedralAngle e.1 e.2 ∧ P.dihedralAngle e.1 e.2 < Real.pi) ∧
    (P.genDirs = Set.univ \ ⋃ i : Fin P.M, {ξ : S2 | inner ℝ (P.n i) ξ.1 = 0} ∧
      IsOpen P.genDirs ∧
      σSphere P.genDirs = 1 ∧
      P.genDirs ⊆ segmentFreeDirs P.carrier) ∧
    (∀ {ξ : S2}, ξ ∈ P.genDirs →
      shadowBoundary P.carrier ξ.1 = ⋃ e ∈ P.shadowEdges ξ, P.edgeSegment e.1 e.2) ∧
    (∀ {C : Set R3}, IsConvexBody C → (∀ x : R3, x ∈ C ↔ -x ∈ C) → (0 : R3) ∈ interior C →
      ∀ {ξ : S2}, ξ ∈ P.genDirs →
        shadowBoundaryLength C P.carrier ξ = ENNReal.ofReal (P.silhouetteSum C ξ)) := by
  have hdihedral : ∀ e ∈ P.edgeFinset,
      0 < P.dihedralAngle e.1 e.2 ∧ P.dihedralAngle e.1 e.2 < Real.pi := fun e he =>
    P.dihedralAngle_pos_and_lt_pi (ne_of_lt ((P.mem_edgeFinset e).mp he).1)
      ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩
  have hsh_eq : ∀ {ξ : S2}, ξ ∈ P.genDirs →
      shadowBoundary P.carrier ξ.1 = ⋃ e ∈ P.shadowEdges ξ, P.edgeSegment e.1 e.2 := by
    intro ξ hξ
    have hseg : ξ ∈ segmentFreeDirs P.carrier := P.genDirs_subset_segmentFreeDirs hξ
    obtain ⟨_, _, _, hpolar, _⟩ :=
      obs_shadow_curve_and_length P.carrier_isConvexBody P.zero_mem_interior hseg
    obtain ⟨hcont, hparam, _, hmem⟩ :=
      hpolar (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)
    exact P.shadowBoundary_eq_biUnion_shadowEdges hξ (polarBasis_orthonormal ξ)
      hcont (image_Icc_of_isSimpleClosedParam hparam) hmem
  refine ⟨hdihedral,
    ⟨P.genDirs_eq_sdiff_greatCircles, P.genDirs_isOpen, P.genDirs_measure_one,
      P.genDirs_subset_segmentFreeDirs⟩,
    hsh_eq, ?_⟩
  intro C hC hCsym h0C ξ hξ
  have hseg : ξ ∈ segmentFreeDirs P.carrier := P.genDirs_subset_segmentFreeDirs hξ
  obtain ⟨_, _, _, hpolar, _⟩ :=
    obs_shadow_curve_and_length P.carrier_isConvexBody P.zero_mem_interior hseg
  obtain ⟨hcont, hparam, _, hmem⟩ :=
    hpolar (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)
  unfold shadowBoundaryLength canonicalShadowCurve
  rw [cLength_eq_curveVar C _ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact polytope_shadowCurve_var_aux P hξ (polarBasis_orthonormal ξ)
    (fun x => gauge_nonneg x)
    (fun r hr x => convexBody_gauge_smul_of_nonneg C hr x)
    (fun x => gauge_neg_of_symm hCsym x)
    (fun a b c hab hbc => curveVar_add hC h0C _ hab hbc)
    hcont (image_Icc_of_isSimpleClosedParam hparam) hmem

theorem lemma_polyhedral_crofton (P : IrredundantPolytope) {C : Set R3}
    (hC : IsConvexBody C) (hCsym : ∀ x : R3, x ∈ C ↔ -x ∈ C) (h0C : (0 : R3) ∈ interior C) :
    (∀ e ∈ P.edgeFinset,
      σSphere (P.doubleWedge e) = ENNReal.ofReal (P.dihedralAngle e.1 e.2 / Real.pi)) ∧
    Integrable (fun ξ : S2 => (shadowBoundaryLength C P.carrier ξ).toReal) σSphere ∧
    (∫ ξ : S2, (shadowBoundaryLength C P.carrier ξ).toReal ∂σSphere =
      (1 / Real.pi) * ∑ e ∈ P.edgeFinset,
        minkowskiNorm C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2) ∧
    ((1 / Real.pi) * ∑ e ∈ P.edgeFinset,
      ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 = 4 * meanWidth P.carrier) := by
  have instS2 : CompactSpace S2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  obtain ⟨hdihedral, _, hsh_eq, hsh_len⟩ := obs_polyhedral_silhouette P
  have hwedge : ∀ e ∈ P.edgeFinset,
      σSphere (P.doubleWedge e) = ENNReal.ofReal (P.dihedralAngle e.1 e.2 / Real.pi) := by
    intro e he
    have hlt := ((P.mem_edgeFinset e).mp he).1
    exact σSphere_dihedral_wedge (P.hn e.1) (P.hn e.2)
      (fun h => (ne_of_lt hlt) (P.n_injective h))
      (P.n_ne_neg_of_nonempty_edgeSegment ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩)
  have hgen_ae : ∀ᵐ ξ ∂σSphere, ξ ∈ P.genDirs := by
    rw [ae_iff]
    exact P.genDirs_compl_measure_zero
  have hae_len : (fun ξ : S2 => (shadowBoundaryLength C P.carrier ξ).toReal) =ᵐ[σSphere]
      P.silhouetteSum C := by
    filter_upwards [hgen_ae] with ξ hξ
    rw [hsh_len hC hCsym h0C hξ, ENNReal.toReal_ofReal (P.silhouetteSum_nonneg C ξ)]
  have hint_len : Integrable (fun ξ : S2 => (shadowBoundaryLength C P.carrier ξ).toReal) σSphere :=
    (P.silhouetteSum_integrable C).congr hae_len.symm
  have hid1 : ∫ ξ : S2, (shadowBoundaryLength C P.carrier ξ).toReal ∂σSphere =
      (1 / Real.pi) * ∑ e ∈ P.edgeFinset,
        minkowskiNorm C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2 := by
    rw [integral_congr_ae hae_len]
    unfold IrredundantPolytope.silhouetteSum
    have hint_e : ∀ e ∈ P.edgeFinset,
        Integrable (fun ξ : S2 =>
          if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            minkowskiNorm C (P.edgeQ e - P.edgeP e) else 0) σSphere := by
      intro e _
      have heq_ind : (fun ξ : S2 =>
            if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
              minkowskiNorm C (P.edgeQ e - P.edgeP e) else 0) =
          (P.doubleWedge e).indicator
            (fun _ => minkowskiNorm C (P.edgeQ e - P.edgeP e)) := by
        funext ξ
        by_cases h : ξ ∈ P.doubleWedge e
        · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
        · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
      rw [heq_ind]
      exact (integrable_const _).indicator (P.doubleWedge_isOpen e).measurableSet
    rw [integral_finsetSum P.edgeFinset hint_e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have heq_ind : (fun ξ : S2 =>
          if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            minkowskiNorm C (P.edgeQ e - P.edgeP e) else 0) =
        (P.doubleWedge e).indicator
          (fun _ => minkowskiNorm C (P.edgeQ e - P.edgeP e)) := by
      funext ξ
      by_cases h : ξ ∈ P.doubleWedge e
      · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
      · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
    have hθ_nonneg : 0 ≤ P.dihedralAngle e.1 e.2 / Real.pi :=
      div_nonneg (hdihedral e he).1.le Real.pi_pos.le
    rw [heq_ind, integral_indicator_const _ (P.doubleWedge_isOpen e).measurableSet, smul_eq_mul,
      Measure.real, hwedge e he, ENNReal.toReal_ofReal hθ_nonneg]
    ring
  have hid2 : (1 / Real.pi) * ∑ e ∈ P.edgeFinset,
      ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 = 4 * meanWidth P.carrier := by
    have hint_proj_e : ∀ e ∈ P.edgeFinset,
        Integrable (fun ξ : S2 =>
          if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            ‖piW ξ.1 (P.edgeQ e - P.edgeP e)‖ else 0) σSphere := by
      intro e _
      let d : R3 := P.edgeQ e - P.edgeP e
      have hcont_proj : Continuous (fun ξ : S2 => ‖piW ξ.1 d‖) := by
        have heq_norm : (fun ξ : S2 => ‖piW ξ.1 d‖) =
            fun ξ : S2 => ‖d - inner ℝ d ξ.1 • ξ.1‖ := by
          funext ξ
          change ‖(piW ξ.1 d : R3)‖ = _
          rw [piW_coe_eq_sub_inner (mem_sphere_zero_iff_norm.mp ξ.2) d]
        rw [heq_norm]
        exact (continuous_const.sub
          ((continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).smul
            continuous_subtype_val)).norm
      have heq_ind : (fun ξ : S2 =>
            if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
              ‖piW ξ.1 d‖ else 0) =
          (P.doubleWedge e).indicator (fun ξ : S2 => ‖piW ξ.1 d‖) := by
        funext ξ
        by_cases h : ξ ∈ P.doubleWedge e
        · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
        · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
      rw [heq_ind]
      exact (hcont_proj.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (P.doubleWedge_isOpen e).measurableSet
    have hterm_wedge : ∀ e ∈ P.edgeFinset,
        ∫ ξ : S2,
          (if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            ‖piW ξ.1 (P.edgeQ e - P.edgeP e)‖ else 0) ∂σSphere =
          (1 / 4) * ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 := by
      intro e he
      have hlt := ((P.mem_edgeFinset e).mp he).1
      obtain ⟨hd1, hd2⟩ := P.inner_n_edgeQ_sub_edgeP he
      obtain ⟨hrot, hquarter⟩ := integral_proj_norm_dihedral_wedge
        (P.hn e.1) (P.hn e.2)
        (fun h => (ne_of_lt hlt) (P.n_injective h))
        (P.n_ne_neg_of_nonempty_edgeSegment ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩)
        hd1 hd2
      exact hrot.trans hquarter
    have hsum_quarter :
        (1 / 4) * ∑ e ∈ P.edgeFinset, ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 =
          ∫ ξ : S2, (∑ e ∈ P.edgeFinset,
            if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
              ‖piW ξ.1 (P.edgeQ e - P.edgeP e)‖ else 0) ∂σSphere := by
      rw [integral_finsetSum P.edgeFinset hint_proj_e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hterm_wedge e he]
      ring
    let hP_fn : S2 → ℝ := fun u => supportFn P.carrier u.1
    have hhP_cont : Continuous hP_fn :=
      (supportFn_continuous P.carrier_isConvexBody.isCompact
        P.carrier_isConvexBody.nonempty).comp continuous_subtype_val
    obtain ⟨hgc_basis, _, _, hgc_int⟩ := lemma_great_circle_avg hhP_cont
    have hcauchy_ae :
        (fun ξ : S2 => ∑ e ∈ P.edgeFinset,
          if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            ‖piW ξ.1 (P.edgeQ e - P.edgeP e)‖ else 0) =ᵐ[σSphere]
        fun ξ : S2 => (2 * Real.pi) * greatCircleAvg hP_fn ξ := by
      filter_upwards [hgen_ae] with ξ hξ
      have hcauchy := polytope_cauchy_2d_aux P hξ (polarBasis_orthonormal ξ) (hsh_eq hξ)
      have hbasis := hgc_basis ξ (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)
      rw [hcauchy, hbasis]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
      rfl
    have hsum_eq_pi_mw :
        (1 / 4) * ∑ e ∈ P.edgeFinset, ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 =
          Real.pi * meanWidth P.carrier := by
      rw [hsum_quarter, integral_congr_ae hcauchy_ae, integral_const_mul, hgc_int,
        meanWidth_eq_two_expect_supportFn P.carrier_isConvexBody.isCompact
          P.carrier_isConvexBody.nonempty]
      dsimp only [hP_fn]
      ring
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc (1 / Real.pi) * ∑ e ∈ P.edgeFinset,
          ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2
        = (4 / Real.pi) * ((1 / 4) * ∑ e ∈ P.edgeFinset,
            ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2) := by
          field_simp [hpi_ne]
      _ = (4 / Real.pi) * (Real.pi * meanWidth P.carrier) := by rw [hsum_eq_pi_mw]
      _ = 4 * meanWidth P.carrier := by field_simp [hpi_ne]
  exact ⟨hwedge, hint_len, hid1, hid2⟩

theorem theorem_short_shadow_boundary {K : Set R3}
    (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K)
    (hB : unitBall ⊆ centralSymmetral K)
    (hmw : meanWidth (centralSymmetral K) < 3) :
    ∃ ξ ∈ segmentFreeDirs K, shadowBoundaryLength (centralSymmetral K) K ξ < 12 := by
  have instS2 : CompactSpace S2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  let Δ : Set R3 := centralSymmetral K
  have hΔ : IsConvexBody Δ := centralSymmetral_isConvexBody hK
  have h0Δ : (0 : R3) ∈ interior Δ := zero_mem_interior_centralSymmetral hK
  have hΔsym : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ := centralSymmetral_symm K
  let η : ℝ := 12 - 4 * meanWidth Δ
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hmw_Δ_nonneg : 0 ≤ meanWidth Δ := by
    rw [meanWidth_eq_two_expect_supportFn hΔ.isCompact hΔ.nonempty]
    refine mul_nonneg zero_le_two (integral_nonneg fun u => ?_)
    have h0_mem : (0 : R3) ∈ Δ := interior_subset h0Δ
    simpa using inner_le_supportFn hΔ.isCompact h0_mem u.1
  have h12_sub_nonneg : 0 ≤ 12 - η := by dsimp only [η]; linarith
  have hnorm_Δ_le : ∀ v : R3, minkowskiNorm Δ v ≤ ‖v‖ := by
    obtain ⟨R₀, hR₀⟩ := hΔ.isBounded.subset_closedBall (0 : R3)
    let R : ℝ := max 1 R₀
    have hΔ_ball : Δ ⊆ Metric.closedBall (0 : R3) R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right 1 R₀))
    intro v
    have hb := (gauge_bounds_of_closedBalls zero_lt_one (le_max_left 1 R₀) hB hΔ_ball v).2
    simpa using hb
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hε_le1 : ∀ k : ℕ, ε k ≤ 1 := fun k => by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose P hP0 hKP hPK' hPinv using fun k : ℕ => lemma_outer_polytope hK h0 (hε_pos k)
  have hmw_Pk_le : ∀ k : ℕ, meanWidth (P k).carrier ≤ (1 + ε k) * meanWidth Δ := by
    intro k
    have h1ε_pos : 0 < 1 + ε k := by linarith [hε_pos k]
    have hsupp_le : ∀ u : R3, supportFn (P k).carrier u ≤ (1 + ε k) * supportFn K u := by
      intro u
      rw [supportFn_le_iff (P k).carrier_isConvexBody.isCompact (P k).carrier_isConvexBody.nonempty]
      intro x hx
      have hxK : (1 + ε k)⁻¹ • x ∈ K := hPinv k x hx
      have hle := inner_le_supportFn hK.isCompact hxK u
      rw [inner_smul_left, RCLike.conj_to_real] at hle
      have hmul := mul_le_mul_of_nonneg_left hle h1ε_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ h1ε_pos.ne', one_mul] at hmul
    change meanWidth (P k).carrier ≤ (1 + ε k) * meanWidth (centralSymmetral K)
    rw [meanWidth_centralSymmetral hK,
      meanWidth_eq_two_expect_supportFn (P k).carrier_isConvexBody.isCompact
        (P k).carrier_isConvexBody.nonempty,
      meanWidth_eq_two_expect_supportFn hK.isCompact hK.nonempty]
    have hintP : Integrable (fun u : S2 => supportFn (P k).carrier u.1) σSphere :=
      ((supportFn_continuous (P k).carrier_isConvexBody.isCompact
        (P k).carrier_isConvexBody.nonempty).comp
        continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintK : Integrable (fun u : S2 => supportFn K u.1) σSphere :=
      ((supportFn_continuous hK.isCompact hK.nonempty).comp
        continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_le : ∫ u : S2, supportFn (P k).carrier u.1 ∂σSphere ≤
        (1 + ε k) * ∫ u : S2, supportFn K u.1 ∂σSphere := by
      rw [← integral_const_mul]
      exact integral_mono hintP (hintK.const_mul (1 + ε k)) fun u => hsupp_le u.1
    linarith
  let Ω : Set S2 := segmentFreeDirs K ∩ ⋂ k : ℕ, (P k).genDirs
  have hELR := theorem_elr_segment_free_measure_zero hK
  have hΩ_meas : MeasurableSet Ω :=
    hELR.1.inter (MeasurableSet.iInter fun k => (P k).genDirs_isOpen.measurableSet)
  have hΩ_compl_zero : σSphere Ωᶜ = 0 := by
    have hcompl_eq : Ωᶜ = (Set.univ \ segmentFreeDirs K) ∪ ⋃ k : ℕ, ((P k).genDirs)ᶜ := by
      ext ξ
      simp [Ω]
    rw [hcompl_eq]
    exact measure_union_null hELR.2.1
      (measure_iUnion_null fun k => (P k).genDirs_compl_measure_zero)
  have hΩ_ae : ∀ᵐ ξ ∂σSphere, ξ ∈ Ω := by
    rw [ae_iff]
    exact hΩ_compl_zero
  let f : ℕ → S2 → ℝ := fun k =>
    Ω.indicator (fun ξ => (shadowBoundaryLength Δ (P k).carrier ξ).toReal)
  have hf_eq_sil : ∀ k : ℕ, f k = Ω.indicator ((P k).silhouetteSum Δ) := by
    intro k
    funext ξ
    by_cases hξ : ξ ∈ Ω
    · have hξ_gen : ξ ∈ (P k).genDirs := Set.mem_iInter.mp hξ.2 k
      have hlen := (obs_polyhedral_silhouette (P k)).2.2.2 hΔ hΔsym h0Δ hξ_gen
      simp only [f, Set.indicator_of_mem hξ, hlen,
        ENNReal.toReal_ofReal ((P k).silhouetteSum_nonneg Δ ξ)]
    · simp [f, Set.indicator_of_notMem hξ]
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k => by
    rw [hf_eq_sil k]
    exact ((P k).silhouetteSum_measurable Δ).indicator hΩ_meas
  have hf_nonneg : ∀ (k : ℕ) (ξ : S2), 0 ≤ f k ξ := fun k ξ => by
    rw [hf_eq_sil k]
    by_cases hξ : ξ ∈ Ω
    · rw [Set.indicator_of_mem hξ]; exact (P k).silhouetteSum_nonneg Δ ξ
    · rw [Set.indicator_of_notMem hξ]
  have hf_int : ∀ k : ℕ, Integrable (f k) σSphere := fun k => by
    rw [hf_eq_sil k]
    exact ((P k).silhouetteSum_integrable Δ).indicator hΩ_meas
  have hf_expect_le : ∀ k : ℕ, ∫ ξ : S2, f k ξ ∂σSphere ≤ (1 + ε k) * (12 - η) := by
    intro k
    obtain ⟨_, _, hid1, hid2⟩ := lemma_polyhedral_crofton (P k) hΔ hΔsym h0Δ
    obtain ⟨hdihedral, _, _, _⟩ := obs_polyhedral_silhouette (P k)
    have hae_fk : f k =ᵐ[σSphere] fun ξ => (shadowBoundaryLength Δ (P k).carrier ξ).toReal := by
      filter_upwards [hΩ_ae] with ξ hξ
      exact Set.indicator_of_mem hξ _
    have hsum_cmp : ∑ e ∈ (P k).edgeFinset,
        minkowskiNorm Δ ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2 ≤
      ∑ e ∈ (P k).edgeFinset,
        ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2 := by
      refine Finset.sum_le_sum fun e he => ?_
      exact mul_le_mul_of_nonneg_right (hnorm_Δ_le _) (hdihedral e he).1.le
    calc ∫ ξ : S2, f k ξ ∂σSphere
        = ∫ ξ : S2, (shadowBoundaryLength Δ (P k).carrier ξ).toReal ∂σSphere :=
          integral_congr_ae hae_fk
      _ = (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            minkowskiNorm Δ ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2 := hid1
      _ ≤ (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2 :=
          mul_le_mul_of_nonneg_left hsum_cmp (by positivity)
      _ = 4 * meanWidth (P k).carrier := hid2
      _ ≤ 4 * ((1 + ε k) * meanWidth Δ) := by linarith [hmw_Pk_le k]
      _ = (1 + ε k) * (12 - η) := by dsimp only [η]; ring
  let G : S2 → ℝ≥0∞ := fun ξ => Filter.liminf (fun k => ENNReal.ofReal (f k ξ)) atTop
  have hfatou : ∫⁻ ξ : S2, G ξ ∂σSphere ≤ ENNReal.ofReal (12 - η) := by
    refine (lemma_fatou_sphere_real hf_meas hf_nonneg hf_int).trans ?_
    have hmono : Filter.liminf (fun k => ENNReal.ofReal (∫ ξ : S2, f k ξ ∂σSphere)) atTop ≤
        Filter.liminf (fun k => ENNReal.ofReal ((1 + ε k) * (12 - η))) atTop :=
      Filter.liminf_le_liminf
        (Eventually.of_forall fun k => ENNReal.ofReal_le_ofReal (hf_expect_le k))
    have htend : Tendsto (fun k => ENNReal.ofReal ((1 + ε k) * (12 - η))) atTop
        (𝓝 (ENNReal.ofReal (12 - η))) := by
      have hreal0 : Tendsto (fun k => (1 + ε k) * (12 - η)) atTop
          (𝓝 ((1 + 0) * (12 - η))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add hε_tendsto).mul
          (tendsto_const_nhds (x := 12 - η))
      have hreal : Tendsto (fun k => (1 + ε k) * (12 - η)) atTop (𝓝 (12 - η)) := by
        simpa using hreal0
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact hmono.trans_eq htend.liminf_eq
  have hex_ξ : ∃ ξ ∈ Ω, G ξ ≤ ENNReal.ofReal (12 - η) := by
    by_contra hall
    push Not at hall
    let c : ℝ≥0∞ := ENNReal.ofReal (12 - η)
    have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hG_meas : Measurable G := Measurable.liminf fun k => (hf_meas k).ennreal_ofReal
    let H : S2 → ℝ≥0∞ := fun ξ => G ξ - c
    have hH_meas : Measurable H := hG_meas.sub measurable_const
    have hG_ae_eq : G =ᵐ[σSphere] fun ξ => H ξ + c := by
      filter_upwards [hΩ_ae] with ξ hξ
      exact (tsub_add_cancel_of_le (hall ξ hξ).le).symm
    have hlin : (∫⁻ ξ : S2, H ξ ∂σSphere) + c ≤ c := by
      have h1 : ∫⁻ ξ : S2, (H ξ + c) ∂σSphere = (∫⁻ ξ : S2, H ξ ∂σSphere) + c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [← h1, ← lintegral_congr_ae hG_ae_eq]
      exact hfatou
    have hH_le0 : ∫⁻ ξ : S2, H ξ ∂σSphere ≤ 0 :=
      (ENNReal.add_le_add_iff_right hc_ne_top).mp (by simpa using hlin)
    have hH_ae0 : H =ᵐ[σSphere] 0 :=
      (lintegral_eq_zero_iff hH_meas).mp (nonpos_iff_eq_zero.mp hH_le0)
    obtain ⟨ξ, hξΩ, hH0⟩ := (hΩ_ae.and hH_ae0).exists
    exact not_lt_of_ge (tsub_eq_zero_iff_le.mp hH0) (hall ξ hξΩ)
  obtain ⟨ξ, hξΩ, hG_le⟩ := hex_ξ
  have hξK : ξ ∈ segmentFreeDirs K := hξΩ.1
  have hξP_gen : ∀ k : ℕ, ξ ∈ (P k).genDirs := fun k => Set.mem_iInter.mp hξΩ.2 k
  have hξP_seg : ∀ k : ℕ, ξ ∈ segmentFreeDirs (P k).carrier := fun k =>
    (P k).genDirs_subset_segmentFreeDirs (hξP_gen k)
  let e1 : Perp ξ.1 := polarBasis1 ξ
  let e2 : Perp ξ.1 := polarBasis2 ξ
  have he : IsOrthonormalPair e1 e2 := polarBasis_orthonormal ξ
  let γ₀ : ℝ → R3 := canonicalShadowCurve K ξ
  let γ : ℕ → ℝ → R3 := fun k => canonicalShadowCurve (P k).carrier ξ
  let D : Set (Perp ξ.1) := projPlane K ξ.1
  let Dk : ℕ → Set (Perp ξ.1) := fun k => projPlane (P k).carrier ξ.1
  have hD_body : IsConvexBody D := (projPlane_isConvexBody hK ξ).1
  have h0D : (0 : Perp ξ.1) ∈ interior D := (obs_outside_shadow hK ξ).2.2.1 h0
  have hDk_body : ∀ k : ℕ, IsConvexBody (Dk k) := fun k =>
    (projPlane_isConvexBody (P k).carrier_isConvexBody ξ).1
  have h0Dk : ∀ k : ℕ, (0 : Perp ξ.1) ∈ interior (Dk k) := fun k =>
    (obs_outside_shadow (P k).carrier_isConvexBody ξ).2.2.1 (hP0 k)
  have hγ₀_sb : ∀ θ : ℝ, γ₀ θ ∈ shadowBoundary K ξ.1 ∧
      piW ξ.1 (γ₀ θ) = polarShadowProj K ξ.1 e1 e2 θ :=
    ((obs_shadow_curve_and_length hK h0 hξK).2.2.2.1 e1 e2 he).2.2.2
  have hγk_sb : ∀ (k : ℕ) (θ : ℝ), γ k θ ∈ shadowBoundary (P k).carrier ξ.1 ∧
      piW ξ.1 (γ k θ) = polarShadowProj (P k).carrier ξ.1 e1 e2 θ := fun k =>
    ((obs_shadow_curve_and_length (P k).carrier_isConvexBody (hP0 k) (hξP_seg k)).2.2.2.1
      e1 e2 he).2.2.2
  have h2K_comp : IsCompact ((2 : ℝ) • K) := by
    have heq : (2 : ℝ) • K = (fun x : R3 => (2 : ℝ) • x) '' K := rfl
    rw [heq]
    exact hK.isCompact.image
      (((continuous_const : Continuous fun _ : R3 => (2 : ℝ))).smul continuous_id)
  have h0_mem_K : (0 : R3) ∈ K := interior_subset h0
  have hPk_sub_2K : ∀ k : ℕ, (P k).carrier ⊆ (2 : ℝ) • K := by
    intro k x hx
    rcases hPK' k hx with ⟨y, hyK, rfl⟩
    let α : ℝ := (1 + ε k) / 2
    have hα0 : 0 ≤ α := by dsimp only [α]; linarith [hε_pos k]
    have hα1 : α ≤ 1 := by dsimp only [α]; linarith [hε_le1 k]
    have hcomb : (1 - α) • (0 : R3) + α • y ∈ K :=
      hK.convex h0_mem_K hyK (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
    refine ⟨(1 - α) • (0 : R3) + α • y, hcomb, ?_⟩
    simp only [smul_zero, zero_add, smul_smul, α]
    have hmul : 2 * ((1 + ε k) / 2) = 1 + ε k := by ring
    rw [hmul]
  have hγ_tendsto : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Tendsto (fun k => γ k θ) atTop (𝓝 (γ₀ θ)) := by
    intro θ _
    let u : Perp ξ.1 := uVec e1 e2 θ
    have hu_ne : u ≠ 0 := by
      intro hu0
      have h1 : ‖u‖ = 1 := norm_uVec_perp he θ
      rw [hu0, norm_zero] at h1
      norm_num at h1
    have hgD_pos : 0 < gauge D u := gauge_pos_of_ne_zero hD_body h0D hu_ne
    have hgDk_pos : ∀ k : ℕ, 0 < gauge (Dk k) u := fun k =>
      gauge_pos_of_ne_zero (hDk_body k) (h0Dk k) hu_ne
    have hray_squeeze : ∀ k : ℕ,
        gauge (Dk k) u ≤ gauge D u ∧ gauge D u ≤ (1 + ε k) * gauge (Dk k) u := by
      intro k
      have h1ε_pos : 0 < 1 + ε k := by linarith [hε_pos k]
      have hmemD : (gauge D u)⁻¹ • u ∈ D := by
        rw [mem_iff_gauge_le_one hD_body h0D,
          convexBody_gauge_smul_of_nonneg D (inv_nonneg.mpr hgD_pos.le),
          inv_mul_cancel₀ hgD_pos.ne']
      have hmemDk1 : (gauge D u)⁻¹ • u ∈ Dk k := Set.image_mono (hKP k) hmemD
      have hle1 : gauge (Dk k) u ≤ gauge D u := by
        have h := (mem_iff_gauge_le_one (hDk_body k) (h0Dk k) _).mp hmemDk1
        rw [convexBody_gauge_smul_of_nonneg (Dk k) (inv_nonneg.mpr hgD_pos.le)] at h
        have hmul := mul_le_mul_of_nonneg_left h hgD_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hgD_pos.ne', one_mul, mul_one] at hmul
      have hmemDk2 : (gauge (Dk k) u)⁻¹ • u ∈ Dk k := by
        rw [mem_iff_gauge_le_one (hDk_body k) (h0Dk k),
          convexBody_gauge_smul_of_nonneg (Dk k) (inv_nonneg.mpr (hgDk_pos k).le),
          inv_mul_cancel₀ (hgDk_pos k).ne']
      rcases hmemDk2 with ⟨x, hxPk, hx_eq⟩
      have hx_inv_K : (1 + ε k)⁻¹ • x ∈ K := hPinv k x hxPk
      have hmemD2 : ((1 + ε k)⁻¹ * (gauge (Dk k) u)⁻¹) • u ∈ D := by
        refine ⟨(1 + ε k)⁻¹ • x, hx_inv_K, ?_⟩
        rw [map_smul, hx_eq, smul_smul]
      have hle2 : gauge D u ≤ (1 + ε k) * gauge (Dk k) u := by
        have h := (mem_iff_gauge_le_one hD_body h0D _).mp hmemD2
        have hnn : 0 ≤ (1 + ε k)⁻¹ * (gauge (Dk k) u)⁻¹ :=
          mul_nonneg (inv_nonneg.mpr h1ε_pos.le) (inv_nonneg.mpr (hgDk_pos k).le)
        rw [convexBody_gauge_smul_of_nonneg D hnn] at h
        have hprod_pos : 0 < (1 + ε k) * gauge (Dk k) u := mul_pos h1ε_pos (hgDk_pos k)
        have hmul := mul_le_mul_of_nonneg_left h hprod_pos.le
        have hcancel : ((1 + ε k) * gauge (Dk k) u) *
            (((1 + ε k)⁻¹ * (gauge (Dk k) u)⁻¹) * gauge D u) = gauge D u := by
          field_simp [h1ε_pos.ne', (hgDk_pos k).ne']
        rwa [hcancel, mul_one] at hmul
      exact ⟨hle1, hle2⟩
    let r_scale : ℕ → ℝ := fun k => gauge D u / gauge (Dk k) u
    have hr_ge1 : ∀ k : ℕ, 1 ≤ r_scale k := fun k =>
      (one_le_div (hgDk_pos k)).mpr (hray_squeeze k).1
    have hr_le : ∀ k : ℕ, r_scale k ≤ 1 + ε k := fun k =>
      (div_le_iff₀ (hgDk_pos k)).mpr (hray_squeeze k).2
    have hpi_scale : ∀ k : ℕ, piW ξ.1 (γ k θ) = r_scale k • piW ξ.1 (γ₀ θ) := by
      intro k
      rw [(hγk_sb k θ).2, (hγ₀_sb θ).2]
      unfold polarShadowProj
      rw [smul_smul]
      congr 1
      dsimp only [r_scale, u, D, Dk]
      have h1 : gauge (projPlane K ξ.1) (uVec e1 e2 θ) ≠ 0 := hgD_pos.ne'
      have h2 : gauge (projPlane (P k).carrier ξ.1) (uVec e1 e2 θ) ≠ 0 := (hgDk_pos k).ne'
      field_simp [h1, h2]
    have hr_tendsto : Tendsto r_scale atTop (𝓝 1) := by
      have h1ε_tend : Tendsto (fun k => 1 + ε k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hε_tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1ε_tend hr_ge1 hr_le
    have hpi_tendsto : Tendsto (fun k => piW ξ.1 (γ k θ)) atTop (𝓝 (piW ξ.1 (γ₀ θ))) := by
      simp_rw [hpi_scale]
      simpa using hr_tendsto.smul_const (piW ξ.1 (γ₀ θ))
    by_contra hnot_tend
    rw [Metric.tendsto_atTop] at hnot_tend
    push Not at hnot_tend
    rcases hnot_tend with ⟨δ₀, hδ₀_pos, hfreq⟩
    choose next_k hnext_ge hnext_dist using hfreq
    let φ : ℕ → ℕ := fun j => Nat.rec (next_k 0) (fun _ prev => next_k (prev + 1)) j
    have hφ_strict : StrictMono φ :=
      strictMono_nat_of_lt_succ fun j => Nat.lt_of_succ_le (hnext_ge (φ j + 1))
    have hφ_dist : ∀ j : ℕ, δ₀ ≤ dist (γ (φ j) θ) (γ₀ θ) := by
      intro j
      cases j with
      | zero => exact hnext_dist 0
      | succ m => exact hnext_dist (φ m + 1)
    have hφ_in_2K : ∀ j : ℕ, γ (φ j) θ ∈ (2 : ℝ) • K := fun j => by
      have hfr := (shadowBoundary_eq_frontier_inter_preimage
        (P (φ j)).carrier_isConvexBody ξ ▸ (hγk_sb (φ j) θ).1).1
      have hmemP : γ (φ j) θ ∈ (P (φ j)).carrier :=
        (convexBody_frontier_eq (P (φ j)).carrier_isConvexBody ▸ hfr).1
      exact hPk_sub_2K (φ j) hmemP
    obtain ⟨x_inf, _, ψ, hψ_strict, hx_tend⟩ := h2K_comp.tendsto_subseq hφ_in_2K
    have hinv_tend : Tendsto (fun j => (1 + ε (φ (ψ j)))⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun j => 1 + ε (φ (ψ j))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          (hε_tendsto.comp (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop))
      simpa using h1.inv₀ one_ne_zero
    have hx_inf_K : x_inf ∈ K := by
      have hseq_K : ∀ j : ℕ, (1 + ε (φ (ψ j)))⁻¹ • γ (φ (ψ j)) θ ∈ K := fun j => by
        have hfr := (shadowBoundary_eq_frontier_inter_preimage
          (P (φ (ψ j))).carrier_isConvexBody ξ ▸ (hγk_sb (φ (ψ j)) θ).1).1
        have hmemP : γ (φ (ψ j)) θ ∈ (P (φ (ψ j))).carrier :=
          (convexBody_frontier_eq (P (φ (ψ j))).carrier_isConvexBody ▸ hfr).1
        exact hPinv (φ (ψ j)) _ hmemP
      have hsmul_tend : Tendsto (fun j => (1 + ε (φ (ψ j)))⁻¹ • γ (φ (ψ j)) θ) atTop (𝓝 x_inf) := by
        simpa using hinv_tend.smul hx_tend
      exact hK.isClosed.mem_of_tendsto hsmul_tend (Eventually.of_forall hseq_K)
    have hpi_x_eq : piW ξ.1 x_inf = piW ξ.1 (γ₀ θ) :=
      tendsto_nhds_unique ((piW ξ.1).continuous.tendsto x_inf |>.comp hx_tend)
        (hpi_tendsto.comp (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop))
    have hγ₀_frD : piW ξ.1 (γ₀ θ) ∈ frontier D :=
      (shadowBoundary_eq_frontier_inter_preimage hK ξ ▸ (hγ₀_sb θ).1).2
    have hγ₀_K : γ₀ θ ∈ K :=
      (convexBody_frontier_eq hK ▸
        (shadowBoundary_eq_frontier_inter_preimage hK ξ ▸ (hγ₀_sb θ).1).1).1
    have hx_eq_γ₀ : x_inf = γ₀ θ :=
      (shadowBoundary_fiber_unique hK hξK hγ₀_frD).unique ⟨hx_inf_K, hpi_x_eq⟩ ⟨hγ₀_K, rfl⟩
    have hdist_zero : Tendsto (fun j => dist (γ (φ (ψ j)) θ) (γ₀ θ)) atTop (𝓝 0) := by
      have h1 := hx_tend.dist (tendsto_const_nhds (x := γ₀ θ))
      simpa [hx_eq_γ₀] using h1
    have hge_δ₀ : δ₀ ≤ 0 :=
      ge_of_tendsto hdist_zero (Eventually.of_forall fun j => hφ_dist (ψ j))
    linarith
  have hlen_Pk_eq : ∀ k : ℕ,
      cLength Δ (γ k) 0 (2 * Real.pi) = ENNReal.ofReal (f k ξ) := by
    intro k
    have hlen := (obs_polyhedral_silhouette (P k)).2.2.2 hΔ hΔsym h0Δ (hξP_gen k)
    dsimp only [f]
    rw [Set.indicator_of_mem hξΩ, hlen,
      ENNReal.toReal_ofReal ((P k).silhouetteSum_nonneg Δ ξ)]
    exact hlen
  have hlsc : shadowBoundaryLength Δ K ξ ≤ ENNReal.ofReal (12 - η) := by
    calc shadowBoundaryLength Δ K ξ
        = cLength Δ γ₀ 0 (2 * Real.pi) := rfl
      _ ≤ Filter.liminf (fun k => cLength Δ (γ k) 0 (2 * Real.pi)) atTop :=
          cLength_le_liminf hΔ h0Δ hγ_tendsto
      _ = G ξ := by dsimp only [G]; simp_rw [hlen_Pk_eq]
      _ ≤ ENNReal.ofReal (12 - η) := hG_le
  have hlt12 : ENNReal.ofReal (12 - η) < (12 : ℝ≥0∞) := by
    have h12 : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
    rw [h12]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 12)).mpr (by linarith)
  exact ⟨ξ, hξK, hlsc.trans_lt hlt12⟩

end

end Hadwiger3D

end

/- Section3 5 MainProof -/
section

open Set Metric Finset Filter
open scoped Topology ENNReal Pointwise

namespace Hadwiger3D

noncomputable section

theorem hadwiger_main_theorem {K : Set R3} (hK : IsConvexBody K) :
    coveringNumber K ≤ 8 ∧ Prop215_ii K 8 := by
  by_cases hCube : IsAffineCube K
  · obtain ⟨_, hc_eq8, _⟩ := obs_affineCube_coveringNumber_eq_eight hCube
    have hcov8 : CoveredByHomothets K 8 := ((coveringNumber_eq_iff hK).mp hc_eq8).1
    have hprop_ii : Prop215_ii K 8 :=
      (prop_equiv_illumination hK (by omega : 1 ≤ 8)).1.mp hcov8.2
    exact ⟨hc_eq8.le, hprop_ii⟩
  · obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
    obtain ⟨M, hJohn_raw⟩ := exists_john_position
      (centralSymmetral_isConvexBody hK) (zero_mem_interior_centralSymmetral hK)
    let b : R3 := -M.symm p₀
    let Ktilde : Set R3 := (fun x => M.symm x + b) '' K
    have hKtilde : IsConvexBody Ktilde := isConvexBody_image_affine hK M.symm b
    have h0_Ktilde : (0 : R3) ∈ interior Ktilde := by
      let φHomeo : R3 ≃ₜ R3 := M.symm.toHomeomorph.trans (Homeomorph.addRight b)
      have hint : interior Ktilde = φHomeo '' interior K := by
        change interior (φHomeo '' K) = φHomeo '' interior K
        exact (φHomeo.image_interior K).symm
      rw [hint]
      refine ⟨p₀, hp₀, ?_⟩
      change M.symm p₀ + (-M.symm p₀) = 0
      abel
    have hJohn : IsInJohnPosition (centralSymmetral Ktilde) := by
      rwa [centralSymmetral_image_affine K M.symm b]
    have hNotCube_tilde : ¬ IsAffineCube Ktilde :=
      fun h => hCube ((isAffineCube_image_affine_iff K M.symm b).mp h)
    have hmw_lt3 : meanWidth (centralSymmetral Ktilde) < 3 :=
      (theorem_mean_width_john_rigidity hKtilde hJohn).2.2.2 hNotCube_tilde
    let Δtilde : Set R3 := centralSymmetral Ktilde
    have hΔtilde : IsConvexBody Δtilde := centralSymmetral_isConvexBody hKtilde
    have h0_Δtilde : (0 : R3) ∈ interior Δtilde := zero_mem_interior_centralSymmetral hKtilde
    obtain ⟨ξ, hξ, hlen_lt12⟩ :=
      theorem_short_shadow_boundary hKtilde h0_Ktilde hJohn.1 hmw_lt3
    let γ : ℝ → R3 := canonicalShadowCurve Ktilde ξ
    obtain ⟨hγ_cont, hγ_param, _, hγ_sb⟩ :=
      (obs_shadow_curve_and_length hKtilde h0_Ktilde hξ).2.2.2.1
        (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)
    have hlen_cLength : cLength Δtilde γ 0 (2 * Real.pi) < 12 := hlen_lt12
    have hfin : cLength Δtilde γ 0 (2 * Real.pi) < ⊤ :=
      hlen_cLength.trans (by norm_num : (12 : ℝ≥0∞) < ⊤)
    let L : ℝ := (cLength Δtilde γ 0 (2 * Real.pi)).toReal
    have hL_ofReal : ENNReal.ofReal L = cLength Δtilde γ 0 (2 * Real.pi) :=
      ENNReal.ofReal_toReal hfin.ne
    have hL_lt12 : L < 12 := by
      have h12 : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
      have hlt := hlen_cLength
      rw [← hL_ofReal, h12] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 12)).mp hlt
    have hL_pos : 0 < L := by
      have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
      have hpi_mem : Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      have hγ_ne : γ 0 ≠ γ Real.pi := fun heq =>
        Real.pi_pos.ne (hγ_param.2.2.2.injOn h0_mem hpi_mem heq)
      have hdiff_ne : γ Real.pi - γ 0 ≠ 0 := sub_ne_zero.mpr hγ_ne.symm
      have hg_pos : 0 < gauge Δtilde (γ Real.pi - γ 0) :=
        gauge_pos_of_ne_zero hΔtilde h0_Δtilde hdiff_ne
      let t2 : Fin 2 → ℝ := ![0, Real.pi]
      have ht2_mono : Monotone t2 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [t2, Real.pi_pos.le] at hij ⊢
      have ht2_mem : ∀ i : Fin 2, t2 i ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        intro i
        fin_cases i
        · simp only [t2, Fin.zero_eta, Matrix.cons_val_zero]
          exact ⟨le_rfl, by positivity⟩
        · simp only [t2, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      have hsum_le := cLength_sum_le Δtilde γ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        ht2_mono ht2_mem
      simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, t2,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hsum_le
      have hle_L : gauge Δtilde (γ Real.pi - γ 0) ≤ L :=
        (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hsum_le
      exact lt_of_lt_of_le hg_pos hle_L
    let V : ℝ → ℝ := fun θ => (cLength Δtilde γ 0 θ).toReal
    obtain ⟨hV_cont, hV_mono⟩ := cLength_continuousOn hΔtilde h0_Δtilde
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hγ_cont.continuousOn hfin
    have hV0 : V 0 = 0 := by simp [V, cLength_self]
    have hV2pi : V (2 * Real.pi) = L := rfl
    have hex_s : ∀ k : Fin 7,
        if k.val = 0 then ∃ θ : ℝ, θ = 0 ∧ θ ∈ Set.Icc 0 (2 * Real.pi) ∧ V θ = (k.val : ℝ) * L / 6
        else if k.val = 6 then
          ∃ θ : ℝ, θ = 2 * Real.pi ∧ θ ∈ Set.Icc 0 (2 * Real.pi) ∧ V θ = (k.val : ℝ) * L / 6
        else ∃ θ : ℝ, θ ∈ Set.Icc 0 (2 * Real.pi) ∧ V θ = (k.val : ℝ) * L / 6 := by
      intro k
      split_ifs with hk0 hk6
      · refine ⟨0, rfl, ⟨le_rfl, by positivity⟩, ?_⟩
        rw [hV0, hk0]; norm_num
      · refine ⟨2 * Real.pi, rfl, ⟨by positivity, le_rfl⟩, ?_⟩
        rw [hV2pi, hk6]; push_cast; ring
      · have hk_le6 : (k.val : ℝ) ≤ 6 := by
          have : k.val ≤ 6 := by omega
          exact_mod_cast this
        have htarget : (k.val : ℝ) * L / 6 ∈ Set.Icc (V 0) (V (2 * Real.pi)) := by
          rw [hV0, hV2pi]
          refine ⟨by positivity, ?_⟩
          have : (k.val : ℝ) * L ≤ 6 * L := mul_le_mul_of_nonneg_right hk_le6 hL_pos.le
          linarith
        obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hV_cont htarget
        exact ⟨θ, hθ_mem, hθ_eq⟩
    let s : Fin 7 → ℝ := fun k =>
      if hk0 : k.val = 0 then 0
      else if hk6 : k.val = 6 then 2 * Real.pi
      else Classical.choose (by
        have h := hex_s k
        simp only [hk0, hk6, ↓reduceIte] at h
        exact h)
    have hs0 : s 0 = 0 := by simp [s]
    have hs6 : s 6 = 2 * Real.pi := by simp [s]
    have hs_spec : ∀ k : Fin 7, s k ∈ Set.Icc 0 (2 * Real.pi) ∧ V (s k) = (k.val : ℝ) * L / 6 := by
      intro k
      dsimp only [s]
      split_ifs with hk0 hk6
      · refine ⟨⟨le_rfl, by positivity⟩, ?_⟩
        rw [hV0, hk0]; norm_num
      · refine ⟨⟨by positivity, le_rfl⟩, ?_⟩
        rw [hV2pi, hk6]; push_cast; ring
      · exact Classical.choose_spec (by
          have h := hex_s k
          simp only [hk0, hk6, ↓reduceIte] at h
          exact h)
    have hs_strict : StrictMono s := by
      intro i j hij
      by_contra hnot
      push Not at hnot
      have hV_le : V (s j) ≤ V (s i) := hV_mono (hs_spec j).1 (hs_spec i).1 hnot
      rw [(hs_spec j).2, (hs_spec i).2] at hV_le
      have hij_r : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      have hlt_mul : (i.val : ℝ) * L < (j.val : ℝ) * L := mul_lt_mul_of_pos_right hij_r hL_pos
      linarith
    have harc_len_lt2 : ∀ i : Fin 6,
        cLength Δtilde γ (s i.castSucc) (s i.succ) < 2 := by
      intro i
      have hs_le0 : 0 ≤ s i.castSucc := (hs_spec i.castSucc).1.1
      have hs_lt_i : s i.castSucc < s i.succ := hs_strict Fin.castSucc_lt_succ
      have hs_le2pi : s i.succ ≤ 2 * Real.pi := (hs_spec i.succ).1.2
      have hadd_total := cLength_add hΔtilde h0_Δtilde γ
        (hs_le0.trans hs_lt_i.le) hs_le2pi
      have hfin_succ : cLength Δtilde γ 0 (s i.succ) < ⊤ := by
        calc cLength Δtilde γ 0 (s i.succ)
            ≤ cLength Δtilde γ 0 (s i.succ) + cLength Δtilde γ (s i.succ) (2 * Real.pi) :=
              le_self_add
          _ = cLength Δtilde γ 0 (2 * Real.pi) := hadd_total.symm
          _ < ⊤ := hfin
      have hadd_i := cLength_add hΔtilde h0_Δtilde γ hs_le0 hs_lt_i.le
      have hfin_cast : cLength Δtilde γ 0 (s i.castSucc) < ⊤ := by
        calc cLength Δtilde γ 0 (s i.castSucc)
            ≤ cLength Δtilde γ 0 (s i.castSucc) + cLength Δtilde γ (s i.castSucc) (s i.succ) :=
              le_self_add
          _ = cLength Δtilde γ 0 (s i.succ) := hadd_i.symm
          _ < ⊤ := hfin_succ
      have hfin_arc : cLength Δtilde γ (s i.castSucc) (s i.succ) < ⊤ := by
        calc cLength Δtilde γ (s i.castSucc) (s i.succ)
            ≤ cLength Δtilde γ 0 (s i.castSucc) + cLength Δtilde γ (s i.castSucc) (s i.succ) :=
              le_add_self
          _ = cLength Δtilde γ 0 (s i.succ) := hadd_i.symm
          _ < ⊤ := hfin_succ
      have hV_add : V (s i.succ) =
          V (s i.castSucc) + (cLength Δtilde γ (s i.castSucc) (s i.succ)).toReal := by
        dsimp only [V]
        rw [hadd_i, ENNReal.toReal_add hfin_cast.ne hfin_arc.ne]
      have harc_toReal : (cLength Δtilde γ (s i.castSucc) (s i.succ)).toReal = L / 6 := by
        have h1 := (hs_spec i.succ).2
        have h2 := (hs_spec i.castSucc).2
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at h1 h2
        linarith
      have harc_eq : cLength Δtilde γ (s i.castSucc) (s i.succ) = ENNReal.ofReal (L / 6) := by
        rw [← harc_toReal, ENNReal.ofReal_toReal hfin_arc.ne]
      rw [harc_eq]
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    have harc_illum : ∀ i : Fin 6, ∃ u_i : R3, u_i ≠ 0 ∧
        ∀ x ∈ γ '' Set.Icc (s i.castSucc) (s i.succ), IlluminatesPoint Ktilde u_i x := by
      intro i
      have hs_lt_i : s i.castSucc < s i.succ := hs_strict Fin.castSucc_lt_succ
      have harc_fr : γ '' Set.Icc (s i.castSucc) (s i.succ) ⊆ frontier Ktilde := by
        rintro _ ⟨θ, _, rfl⟩
        exact (shadowBoundary_eq_frontier_inter_preimage hKtilde ξ ▸ (hγ_sb θ).1).1
      obtain ⟨_, v_i, _, hv_fr⟩ := lemma_curve_covering_short hKtilde h0_Ktilde hs_lt_i
        hγ_cont.continuousOn (harc_len_lt2 i)
      obtain ⟨hv_ne, hillum⟩ := hv_fr harc_fr
      exact ⟨-v_i, neg_ne_zero.mpr hv_ne, hillum⟩
    choose u_arc hu_arc_ne hu_arc_illum using harc_illum
    have hIcc_cover : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∃ i : Fin 6, θ ∈ Set.Icc (s i.castSucc) (s i.succ) := by
      intro θ hθ
      by_cases h1 : θ ≤ s 1
      · refine ⟨0, ?_⟩; change θ ∈ Set.Icc (s 0) (s 1); exact ⟨hs0 ▸ hθ.1, h1⟩
      · by_cases h2 : θ ≤ s 2
        · refine ⟨1, ?_⟩; change θ ∈ Set.Icc (s 1) (s 2); exact ⟨by linarith, h2⟩
        · by_cases h3 : θ ≤ s 3
          · refine ⟨2, ?_⟩; change θ ∈ Set.Icc (s 2) (s 3); exact ⟨by linarith, h3⟩
          · by_cases h4 : θ ≤ s 4
            · refine ⟨3, ?_⟩; change θ ∈ Set.Icc (s 3) (s 4); exact ⟨by linarith, h4⟩
            · by_cases h5 : θ ≤ s 5
              · refine ⟨4, ?_⟩; change θ ∈ Set.Icc (s 4) (s 5); exact ⟨by linarith, h5⟩
              · refine ⟨5, ?_⟩; change θ ∈ Set.Icc (s 5) (s 6); exact ⟨by linarith, hs6 ▸ hθ.2⟩
    have hsb_illum : ∀ x ∈ shadowBoundary Ktilde ξ.1,
        ∃ i : Fin 6, IlluminatesPoint Ktilde (u_arc i) x := by
      intro x hx
      obtain ⟨θ, hθ_Ico, rfl⟩ := hγ_param.2.2.2.surjOn hx
      obtain ⟨i, hθ_arc⟩ := hIcc_cover θ (Set.Ico_subset_Icc_self hθ_Ico)
      exact ⟨i, hu_arc_illum i (γ θ) ⟨θ, hθ_arc, rfl⟩⟩
    have hξ_ne : ξ.1 ≠ 0 := by
      intro h0
      have h1 : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
      rw [h0, norm_zero] at h1
      norm_num at h1
    let u8 : Fin 8 → R3 := fun j =>
      if hj : j.val < 6 then u_arc ⟨j.val, hj⟩
      else if j.val = 6 then ξ.1
      else -ξ.1
    have hu8_ne : ∀ j : Fin 8, u8 j ≠ 0 := by
      intro j
      dsimp only [u8]
      split_ifs with hj6
      · exact hu_arc_ne ⟨j.val, hj6⟩
      · exact hξ_ne
      · exact neg_ne_zero.mpr hξ_ne
    have hillum_all : IlluminatesBoundary Ktilde u8 := by
      refine ⟨hu8_ne, fun x hx_fr => ?_⟩
      by_cases hxsb : x ∈ shadowBoundary Ktilde ξ.1
      · obtain ⟨i, hi_illum⟩ := hsb_illum x hxsb
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        have hi_lt6 : i.val < 6 := i.isLt
        dsimp only [u8]
        simp only [hi_lt6, ↓reduceDIte]
        exact hi_illum
      · have hx_out : x ∈ frontier Ktilde \ shadowBoundary Ktilde ξ.1 := ⟨hx_fr, hxsb⟩
        have hout_iff := ((obs_outside_shadow hKtilde ξ).2.2.2.2.2.1 x hx_fr).2
        rcases hout_iff.mp hx_out with hpos | hneg
        · refine ⟨6, ?_⟩
          change IlluminatesPoint Ktilde ξ.1 x
          exact hpos
        · refine ⟨7, ?_⟩
          change IlluminatesPoint Ktilde (-ξ.1) x
          exact hneg
    have hprop_iv : Prop215_iv Ktilde 8 := ⟨u8, hillum_all⟩
    obtain ⟨_, _, _, h42, h4cov⟩ := prop_equiv_illumination hKtilde (by omega : 1 ≤ 8)
    have hcov_tilde : CoveredByHomothets Ktilde 8 := h4cov.mp hprop_iv
    have hc_tilde_le8 : coveringNumber Ktilde ≤ 8 :=
      (coveringNumber_spec hKtilde).2 8 hcov_tilde
    have hc_le8 : coveringNumber K ≤ 8 := by
      rwa [← fact_coveringNumber_affine_invariant K M.symm b]
    have hprop_ii_tilde : Prop215_ii Ktilde 8 := h42.mp hprop_iv
    have hprop_ii : Prop215_ii K 8 :=
      (prop215_ii_affine_iff K M.symm b 8).mp hprop_ii_tilde
    exact ⟨hc_le8, hprop_ii⟩

end

end Hadwiger3D

end

namespace ConvexCovering

/-- **Prymak's bound for Hadwiger's covering problem in dimension 3.** Every convex body
$K \subseteq \mathbb{R}^3$ is covered by $14$ translates of its interior $\operatorname{int} K$,
repetitions allowed.

Source: Prymak (2023), arXiv:2112.10698; reported in Arman, Bondarenko and Prymak,
arXiv:2404.00547v1, introduction. -/
public theorem prymak2023UpperBound : UniformInteriorTranslateBound 3 14 := by
  intro K hK
  obtain ⟨r, hr, hr', v, hv⟩ :=
    (Hadwiger3D.hadwiger_main_theorem (K := K) ⟨hK.1, hK.2.1, hK.2.2⟩).2
  have hh : CoveredBySmallerPositiveHomothets K 14 := by
    refine ⟨fun _ ↦ r, fun j ↦ v (Fin.ofNat 8 j.val), fun _ ↦ ⟨hr, hr'⟩, ?_⟩
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp (hv hx)
    refine ⟨i.castLE (by decide), y, hy, ?_⟩
    have hi : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    change v (Fin.ofNat 8 i.val) + r • y = r • y + v i
    rw [hi, add_comm]
  exact (directionalInteriorFormulationsEquivalent 3 (by decide) K hK 14).mp
    ((directionalHomothetFormulationsEquivalent 3 (by decide) K hK 14).mpr hh)

end ConvexCovering
