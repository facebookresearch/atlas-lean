/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint

import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

public section

/-!
# The touch chord, the median and the inradius to a side concur

This module proves concurrency of the touch chord, the inradius line and the median
of a nondegenerate triangle in a two-dimensional real Euclidean affine space.

## Main results

* `Affine.Triangle.touchChord_inradius_median_concur` proves concurrency of these
  three whole lines, including triangles with equal adjacent side lengths.

## References

Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes (2007), Lemma 7,
https://yufeizhao.com/olympiad/geolemmas.pdf.
-/

open scoped Affine

namespace Affine.Triangle

private theorem dist_touchpoint_eq
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) :
    dist (t.points i) (t.touchpoint ∅ j) = dist (t.points i) (t.touchpoint ∅ k) := by
  apply (t.isTangentAt_insphere_touchpoint j).dist_eq_of_mem_of_mem
    (t.isTangentAt_insphere_touchpoint k)
  · apply mem_affineSpan
    simp only [Simplex.range_faceOpposite_points, Set.mem_image, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨i, hij, rfl⟩
  · apply mem_affineSpan
    simp only [Simplex.range_faceOpposite_points, Set.mem_image, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨i, hik, rfl⟩

private theorem touchpoint_lineMap
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t.touchpoint ∅ i = AffineMap.lineMap (t.points j) (t.points k)
      ((dist (t.points j) (t.points k) + dist (t.points i) (t.points j) -
        dist (t.points i) (t.points k)) / (2 * dist (t.points j) (t.points k))) := by
  have h₀ : dist (t.points j) (t.touchpoint ∅ i) +
      dist (t.points k) (t.touchpoint ∅ i) = dist (t.points j) (t.points k) := by
    simpa only [dist_comm (t.touchpoint ∅ i) (t.points k)] using
      (t.sbtw_touchpoint_empty hij.symm hjk hik).wbtw.dist_add_dist
  have h₁ : dist (t.points i) (t.touchpoint ∅ j) +
      dist (t.points k) (t.touchpoint ∅ i) = dist (t.points i) (t.points k) := by
    simpa only [dist_comm (t.touchpoint ∅ j) (t.points k),
      dist_touchpoint_eq t hjk.symm hik.symm] using
      (t.sbtw_touchpoint_empty hij hik hjk).wbtw.dist_add_dist
  have h₂ : dist (t.points i) (t.touchpoint ∅ j) +
      dist (t.points j) (t.touchpoint ∅ i) = dist (t.points i) (t.points j) := by
    simpa only [dist_comm (t.touchpoint ∅ k) (t.points j),
      dist_touchpoint_eq t hik hij, dist_touchpoint_eq t hjk hij.symm] using
      (t.sbtw_touchpoint_empty hik hij hjk.symm).wbtw.dist_add_dist
  have hd : 2 * dist (t.points j) (t.touchpoint ∅ i) =
      dist (t.points j) (t.points k) + dist (t.points i) (t.points j) -
        dist (t.points i) (t.points k) := by linarith
  obtain ⟨r, hr, he⟩ := (t.sbtw_touchpoint_empty hij.symm hjk hik).mem_image_Ioo
  have hd' : dist (t.points j) (t.touchpoint ∅ i) =
      r * dist (t.points j) (t.points k) := by
    rw [← he, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos hr.1]
  have hn : dist (t.points j) (t.points k) ≠ 0 :=
    dist_ne_zero.mpr (t.independent.injective.ne hjk)
  have heq : r = (dist (t.points j) (t.points k) +
      dist (t.points i) (t.points j) - dist (t.points i) (t.points k)) /
        (2 * dist (t.points j) (t.points k)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hn)).mpr
    nlinarith [hd, hd']
  rw [← he, ← heq]

/-- **Barycentric weights of the incenter.** In a nondegenerate triangle `t` in a real
inner-product affine space, let `a`, `b`, `c` be the lengths of the sides opposite the
vertices `t.points 0`, `t.points 1`, `t.points 2`. Then the weights of the incenter as an
affine combination of the vertices, `t.excenterWeights ∅`, are `a / (a + b + c)`,
`b / (a + b + c)` and `c / (a + b + c)`. -/
public theorem excenterWeights_empty_eq
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Triangle ℝ P) :
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 2) (t.points 0)
    let c := dist (t.points 0) (t.points 1)
    t.excenterWeights ∅ = ![a / (a + b + c), b / (a + b + c), c / (a + b + c)] := by
  let a := dist (t.points 1) (t.points 2)
  let b := dist (t.points 2) (t.points 0)
  let c := dist (t.points 0) (t.points 1)
  have ha : a ≠ 0 := dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hb : b ≠ 0 := dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hc : c ≠ 0 := dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hs : a + b + c ≠ 0 := by
    have : 0 < a := lt_of_le_of_ne dist_nonneg ha.symm
    have : 0 ≤ b := dist_nonneg
    have : 0 ≤ c := dist_nonneg
    positivity
  have h₀ : t.height 0 = 2 * t.volume / a := by
    have h := t.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
    dsimp [a]
    apply (eq_div_iff ha).mpr
    nlinarith
  have h₁ : t.height 1 = 2 * t.volume / b := by
    have h := t.volume_eq_height_mul (i₁ := 1) (i₂ := 2) (i₃ := 0)
      (by decide) (by decide) (by decide)
    dsimp [b]
    apply (eq_div_iff hb).mpr
    nlinarith
  have h₂ : t.height 2 = 2 * t.volume / c := by
    have h := t.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1)
      (by decide) (by decide) (by decide)
    dsimp [c]
    apply (eq_div_iff hc).mpr
    nlinarith
  change t.excenterWeights ∅ = ![a / (a + b + c), b / (a + b + c), c / (a + b + c)]
  have hv : t.volume ≠ 0 := by
    intro h
    have hz : t.height 0 = 0 := by simpa [h] using h₀
    exact (t.height_pos 0).ne' hz
  ext i
  fin_cases i <;>
    simp [Simplex.excenterWeights, Simplex.excenterWeightsUnnorm, Fin.sum_univ_three,
      h₀, h₁, h₂] <;>
    field_simp [hv, hs]

/-- **The touch chord, the median and the inradius to a side concur.**
Let `ABC` be a nondegenerate triangle in a two-dimensional real Euclidean affine space.
Let its incircle have center `I` and touch `BC`, `CA`, `AB` at `D`, `E`, `F`, respectively,
and let `M` be the midpoint of `BC`. There exists a point on all three whole lines
`EF`, `DI`, and `AM`, including when `AB` and `AC` have equal lengths.

Source: Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes (2007), Lemma 7,
https://yufeizhao.com/olympiad/geolemmas.pdf. -/
public theorem touchChord_inradius_median_concur
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (t : Triangle ℝ P) :
    ∃ N : P,
      N ∈ line[ℝ, t.touchpoint ∅ 1, t.touchpoint ∅ 2] ∧
      N ∈ line[ℝ, t.touchpoint ∅ 0, t.incenter] ∧
      N ∈ line[ℝ, t.points 0, midpoint ℝ (t.points 1) (t.points 2)]
    := by
  let a := dist (t.points 1) (t.points 2)
  let b := dist (t.points 2) (t.points 0)
  let c := dist (t.points 0) (t.points 1)
  have ha : a ≠ 0 := dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hb : b ≠ 0 := dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hc : c ≠ 0 := dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hs : b + c ≠ 0 := by
    have : 0 < b := lt_of_le_of_ne dist_nonneg hb.symm
    have : 0 ≤ c := dist_nonneg
    positivity
  have ht : a + b + c ≠ 0 := by
    have : 0 < a := lt_of_le_of_ne dist_nonneg ha.symm
    have : 0 ≤ b := dist_nonneg
    have : 0 ≤ c := dist_nonneg
    positivity
  have hE : t.touchpoint ∅ 1 = AffineMap.lineMap (t.points 0) (t.points 2)
      ((b + c - a) / (2 * b)) := by
    simpa only [a, b, c, dist_comm (t.points 0) (t.points 2),
      dist_comm (t.points 1) (t.points 0)] using
      touchpoint_lineMap t (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
  have hF : t.touchpoint ∅ 2 = AffineMap.lineMap (t.points 0) (t.points 1)
      ((c + b - a) / (2 * c)) := by
    simpa only [a, b, c, dist_comm (t.points 2) (t.points 1)] using
      touchpoint_lineMap t (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  have hD : t.touchpoint ∅ 0 = AffineMap.lineMap (t.points 1) (t.points 2)
      ((a + c - b) / (2 * a)) := by
    simpa only [a, b, c, dist_comm (t.points 0) (t.points 2)] using
      touchpoint_lineMap t (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hI : t.incenter -ᵥ t.points 0 =
      (b / (a + b + c)) • (t.points 1 -ᵥ t.points 0) +
        (c / (a + b + c)) • (t.points 2 -ᵥ t.points 0) := by
    rw [t.incenter_eq_affineCombination]
    rw [← Finset.sum_smul_vsub_const_eq_affineCombination_vsub
      Finset.univ (t.excenterWeights ∅) t.points (t.points 0)
        (by simp)]
    rw [excenterWeights_empty_eq t]
    simp [Fin.sum_univ_three, a, b, c]
  let N := AffineMap.lineMap (t.points 0) (midpoint ℝ (t.points 1) (t.points 2))
    ((b + c - a) / (b + c))
  refine ⟨N, ?_, ?_, ?_⟩
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨c / (b + c), ?_⟩
    apply (vsub_left_injective (t.points 0))
    dsimp [N]
    rw [AffineMap.lineMap_vsub, hE, hF, AffineMap.lineMap_vsub_left,
      AffineMap.lineMap_vsub_left, AffineMap.lineMap_vsub_left, midpoint_vsub]
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, invOf_eq_inv]
    match_scalars <;> field_simp [hb, hc, hs] <;> ring
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(a + b + c) / (b + c), ?_⟩
    apply (vsub_left_injective (t.points 0))
    dsimp [N]
    rw [AffineMap.lineMap_vsub, hD, AffineMap.lineMap_vsub, hI,
      AffineMap.lineMap_vsub_left, midpoint_vsub]
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, invOf_eq_inv]
    match_scalars <;> field_simp [ha, hs, ht] <;> ring
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨(b + c - a) / (b + c), rfl⟩

end Affine.Triangle
