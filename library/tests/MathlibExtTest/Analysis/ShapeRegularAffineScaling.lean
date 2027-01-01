/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ShapeRegularAffineScaling
import MathlibExt.Analysis.SobolevMorrey.BoxKernel
import MathlibExt.Geometry.Euclidean.SimplexInscribedBall
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! Tests for the affine scaling of Sobolev seminorms between simplices.

* A coordinate function lies in `W^{1,p}` of every filled simplex (`memSobolevOn_coord`), so the
  first-order bounds apply to it on every dilated and translated simplex.
* The identity map turns the operator norm bound into `2 inradius ≤ diam`, an equality for the
  segment `[0, 1]`, so the factor `2` cannot be enlarged.
* The family whose only member is the triangulation by one simplex is shape regular, which makes
  the condition number bound non-vacuous.
-/

open Affine MeasureTheory
open scoped ENNReal ContDiff
open MathlibExt.Analysis.ShapeRegularAffineScalingWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev

namespace MathlibExtTest.ShapeRegularAffineScaling

variable {d : ℕ}

private lemma isCompact_simplexSet (S : Simplex ℝ (E d) d) : IsCompact (simplexSet S) :=
  (Set.finite_range S.points).isCompact_convexHull ℝ

/-! ### Dilations and translations of a simplex -/

private noncomputable def dilation (t : ℝ) (ht : t ≠ 0) : E d ≃L[ℝ] E d :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 t ht)

private lemma dilation_apply (t : ℝ) (ht : t ≠ 0) (x : E d) : dilation t ht x = t • x := rfl

private noncomputable def dilate (t : ℝ) (ht : t ≠ 0) (b : E d) (S : Simplex ℝ (E d) d) :
    Simplex ℝ (E d) d :=
  S.map ((dilation t ht).toLinearEquiv.toLinearMap.toAffineMap + AffineMap.const ℝ (E d) b)
    fun _ _ h => (dilation t ht).injective (add_right_cancel h)

private lemma bijOn_dilate (t : ℝ) (ht : t ≠ 0) (b : E d) (S : Simplex ℝ (E d) d) :
    Set.BijOn (fun x => dilation t ht x + b) (simplexSet S) (simplexSet (dilate t ht b S)) := by
  have h : simplexSet (dilate t ht b S) = (fun x => dilation t ht x + b) '' simplexSet S := by
    rw [simplexSet, simplexSet, Simplex.convexHull_eq_closedInterior,
      Simplex.convexHull_eq_closedInterior]
    exact S.closedInterior_map _
  rw [h]
  exact Set.InjOn.bijOn_image fun x _ y _ hxy => (dilation t ht).injective (add_right_cancel hxy)

/-! ### A coordinate function is a first-order Sobolev function on every filled simplex -/

private lemma isWeakDerivOn_coord (K : Set (E d)) (i j : Fin d) :
    IsWeakDerivOn K (Pi.single j 1) (fun x => x i) (fun _ => if i = j then 1 else 0) := by
  have hc : Continuous fun x : E d => x i := by fun_prop
  refine ⟨hc.locallyIntegrable.locallyIntegrableOn K,
    continuous_const.locallyIntegrable.locallyIntegrableOn K, fun ψ hψ => ?_⟩
  have hout (x : E d) (hx : x ∉ K) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h)
  have hout' (x : E d) (hx : x ∉ K) : partialDeriv j ψ x = 0 := by
    rw [partialDeriv, fderiv_of_notMem_tsupport ℝ fun h => hx (hψ.2.2 h)]
    rfl
  have hd : Continuous (partialDeriv j ψ) :=
    ((hψ.1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hcoord (x : E d) : fderiv ℝ (fun x : E d => x i) x (EuclideanSpace.single j 1) =
      if i = j then 1 else 0 := by
    have h : HasFDerivAt (fun x : E d => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    rw [h.fderiv]
    simp
  rw [MathlibExt.Analysis.BoxKernel.mixedDeriv_pure, Function.iterate_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hout' x hx, mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hout x hx, mul_zero]]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (f := fun x : E d => x i) (g := ψ) (v := EuclideanSpace.single j 1) ?_ ?_ ?_ ?_ ?_
  · simpa [hcoord, partialDeriv] using h
  · simp only [hcoord]
    exact (hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1).const_mul _
  · exact (hc.mul hd).integrable_of_hasCompactSupport
      (hψ.2.1.fderiv_apply ℝ (EuclideanSpace.single j 1)).mul_left
  · exact (hc.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left
  · exact fun x _ => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  · exact fun x _ => hψ.1.differentiable (by simp) x

private lemma memSobolevOn_coord (S : Simplex ℝ (E d) d) (p : ℝ≥0∞) (i : Fin d) :
    MemSobolevOn 1 p (simplexSet S) (fun x => x i) := by
  have hK := isCompact_simplexSet S
  have hfin : IsFiniteMeasure ((volume : Measure (E d)).restrict (simplexSet S)) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hc : Continuous fun x : E d => x i := by fun_prop
  have hmem : MemLp (fun x : E d => x i) p (volume.restrict (simplexSet S)) := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable M
      ((ae_restrict_iff' hK.measurableSet).mpr (ae_of_all _ hM))
  refine ⟨hmem, ENNReal.sum_lt_top.mpr fun α hα => ?_⟩
  have hsum : ∑ i, α i ≤ 1 := (Finset.mem_filter.mp hα).2
  by_cases h0 : α = 0
  · subst h0
    exact (iInf₂_le _ ⟨hc.aestronglyMeasurable,
      isWeakDerivOn_zero_self (hc.locallyIntegrable.locallyIntegrableOn _)⟩).trans_lt hmem
  · obtain ⟨j, hj⟩ : ∃ j, α = Pi.single j 1 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
      have hj' : α j ≠ 0 := hj
      have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
      refine ⟨j, funext fun k => ?_⟩
      by_cases hk : k = j
      · subst hk
        rw [Pi.single_eq_same]
        omega
      · have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
        rw [Pi.single_eq_of_ne hk]
        omega
    subst hj
    exact (iInf₂_le _ ⟨aestronglyMeasurable_const, isWeakDerivOn_coord _ i j⟩).trans_lt
      (memLp_const _)

-- One constant bounds the first-order seminorms of a coordinate function on all dilated and
-- translated copies of all simplices, for every exponent `p`, with the stated factors.
example [NeZero d] (i : Fin d) : ∃ C : ℝ, ∀ (S : Simplex ℝ (E d) d) (p : ℝ≥0∞), 1 ≤ p →
    ∀ (t : ℝ) (ht : t ≠ 0) (b : E d),
      MemSobolevOn 1 p (simplexSet S) (fun x => (t • x + b) i) ∧
      sobolevSeminorm 1 p (simplexSet (dilate t ht b S)) (fun x => x i) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖(dilation (d := d) t ht).symm.toContinuousLinearMap‖ *
          ENNReal.ofReal |LinearMap.det (dilation (d := d) t ht).toLinearEquiv.toLinearMap| ^
            ((p.toReal)⁻¹ : ℝ) *
          sobolevSeminorm 1 p (simplexSet S) (fun x => (t • x + b) i) := by
  obtain ⟨C, _, h⟩ := (shape_regular_affine_scaling (d := d)).1 1
  refine ⟨C, fun S p hp t ht b => ?_⟩
  obtain ⟨h1, h2, _⟩ := h S S.inradius_pos p hp (dilate t ht b S) (Simplex.inradius_pos _)
    (dilation t ht) b (bijOn_dilate t ht b S) (fun x => x i) (memSobolevOn_coord _ p i)
  rw [pow_one] at h2
  exact ⟨h1, h2⟩

/-! ### The operator norm bounds -/

private lemma bijOn_refl (S : Simplex ℝ (E d) d) :
    Set.BijOn (fun x => ContinuousLinearEquiv.refl ℝ (E d) x + 0) (simplexSet S)
      (simplexSet S) :=
  (Set.bijOn_id (simplexSet S)).congr fun x _ => (add_zero x).symm

private lemma norm_refl [NeZero d] :
    ‖(ContinuousLinearEquiv.refl ℝ (E d)).toContinuousLinearMap‖ = 1 := by
  have : Nontrivial (E d) := inferInstance
  exact ContinuousLinearMap.norm_id

-- For the identity map the bound says that the inscribed ball is no wider than the simplex.
private theorem two_mul_inradius_le_diam [NeZero d] (S : Simplex ℝ (E d) d) :
    2 * S.inradius ≤ Metric.diam (simplexSet S) := by
  have h := ((shape_regular_affine_scaling (d := d)).2.1 S S.inradius_pos S S.inradius_pos
    (.refl ℝ (E d)) 0 (bijOn_refl S)).1
  rw [norm_refl, one_le_div (by have := S.inradius_pos; positivity)] at h
  exact h

private noncomputable def seg : Simplex ℝ (E 1) 1 :=
  ⟨![0, EuclideanSpace.single 0 1], affineIndependent_of_ne ℝ (by simp [eq_comm])⟩

-- On the unit segment the bound is an equality.
example : 2 * seg.inradius = Metric.diam (simplexSet seg) := by
  have hr := (seg.largest_closedBall (seg.affineSpan_eq_top finrank_euclideanSpace_fin)).2.2.1
  have hd : dist (seg.points 0) (seg.points 1) = 1 := by simp [seg]
  have hrange : Set.range seg.points = {seg.points 0, seg.points 1} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [hr, simplexSet, convexHull_diam, hrange, Metric.diam_pair, hd, Fin.sum_univ_two]
  norm_num [hd]

/-! ### Shape regularity -/

private lemma isShapeRegular_singleton [NeZero d] (S : Simplex ℝ (E d) d) :
    IsShapeRegular {{S}} (Metric.diam (simplexSet S) / S.inradius) := by
  have hr := S.inradius_pos
  refine ⟨div_pos (lt_of_lt_of_le (by positivity) (two_mul_inradius_le_diam S)) hr, ?_⟩
  rintro _ rfl _ rfl
  exact ⟨hr, le_rfl⟩

-- The condition number of an affine map of a reference simplex onto `S` is at most a constant of
-- the reference simplex times the ratio of the diameter of `S` to its inradius.
example [NeZero d] (S_hat : Simplex ℝ (E d) d) : ∃ Cref : ℝ, 0 ≤ Cref ∧
    ∀ (S : Simplex ℝ (E d) d) (e : E d ≃L[ℝ] E d) (b : E d),
      Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S) →
      ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤
        Cref * (Metric.diam (simplexSet S) / S.inradius) := by
  obtain ⟨Cref, h0, h⟩ :=
    (shape_regular_affine_scaling (d := d)).2.2 S_hat S_hat.inradius_pos
  exact ⟨Cref, h0, fun S e b hmap => h _ _ (isShapeRegular_singleton S) _ rfl S rfl e b hmap⟩

end MathlibExtTest.ShapeRegularAffineScaling
