/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths


/-!
# The Gergonne point

The three lines from the vertices of a nondegenerate triangle in a two-dimensional real
Euclidean affine space to the points where the incircle touches the opposite sides meet at a
common point in the strict interior of the triangle.

The common point is the affine combination of the vertices with weights proportional to the
reciprocals of the incircle tangent lengths. Each touchpoint lies strictly between the
endpoints of its side, so the vector from each side's first endpoint to its touchpoint is a
positive multiple of the vector from the touchpoint to the second endpoint; the reciprocal
weights balance these multiples, putting the affine combination on every cevian. All weights
are positive, so the point lies in the strict interior.

## Main results

- `Affine.Triangle.gergonne_point_exists`: the incircle contact cevians of a nondegenerate
  triangle concur at a point in the strict interior of the triangle.

## References

* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.4.1, p. 60,
  <https://kskedlaya.org/geometryunbound/gu-060118.pdf>.
* Roger A. Johnson, *Modern Geometry* (1929), §291 a, p. 184,
  <https://archive.org/details/bwb_P9-AFM-481>.
* Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411, April 2013,
  §3.2.2, pp. 29–30,
  <https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf>.
-/

@[expose] public section

set_option autoImplicit false

open scoped Affine BigOperators

namespace Affine.Triangle

/-- The tangent length from vertex `i`: the semiperimeter minus the opposite side length. -/
private noncomputable def gergonneTangent {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (t : Triangle ℝ P)
    (i : Fin 3) : ℝ :=
  (∑ k : Fin 3, dist (t.points (k + 1)) (t.points (k + 2))) / 2 -
    dist (t.points (i + 1)) (t.points (i + 2))

/-- Unnormalized barycentric weight at `i`: the reciprocal of the tangent length at `i`. -/
private noncomputable def gergonneWeight {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (t : Triangle ℝ P)
    (i : Fin 3) : ℝ :=
  1 / gergonneTangent t i

/-- Normalized barycentric weights: `gergonneWeight` divided by its sum. -/
private noncomputable def gergonneU {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (t : Triangle ℝ P)
    (i : Fin 3) : ℝ :=
  gergonneWeight t i / ∑ j, gergonneWeight t j

/-- The ratio along side `j`: the distance from its first endpoint to the touchpoint divided
by the distance from the touchpoint to its second endpoint. -/
private noncomputable def gergonneRatio {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (t : Triangle ℝ P)
    (j : Fin 3) : ℝ :=
  dist (t.points (j + 1)) (t.touchpoint ∅ j) / dist (t.touchpoint ∅ j) (t.points (j + 2))

/-- Two weighted endpoint vectors combine into one weighted cevian vector when the weights
balance the side ratio: if `d -ᵥ a = ρ • (b -ᵥ d)` and `β = ρ * α`, then
`α • (a -ᵥ c) + β • (b -ᵥ c) = (α + β) • (d -ᵥ c)`. -/
private theorem gergonne_cevian_vsub {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AffineSpace V P] {a b c d : P} {α β ρ : ℝ} (hρ : d -ᵥ a = ρ • (b -ᵥ d))
    (hbal : β = ρ * α) :
    α • (a -ᵥ c) + β • (b -ᵥ c) = (α + β) • (d -ᵥ c) := by
  have e1 : a -ᵥ c = -(ρ • (b -ᵥ d)) + (d -ᵥ c) := by
    have hcancel : (a -ᵥ d) + (d -ᵥ c) = a -ᵥ c := vsub_add_vsub_cancel _ _ _
    have hneg : a -ᵥ d = -(ρ • (b -ᵥ d)) := by rw [← hρ, neg_vsub_eq_vsub_rev]
    rw [← hcancel, hneg]
  have e2 : b -ᵥ c = (b -ᵥ d) + (d -ᵥ c) := (vsub_add_vsub_cancel _ _ _).symm
  have hkey : β • (b -ᵥ d) = α • (ρ • (b -ᵥ d)) := by rw [hbal, mul_smul, smul_comm]
  rw [e1, e2]
  simp only [smul_add, smul_neg, add_smul]
  rw [hkey]
  abel

/-- **The incircle contact cevians meet at the Gergonne point inside the triangle.**
For a nondegenerate triangle in a two-dimensional real Euclidean affine space, the three lines
from its vertices to the points where the incircle touches the opposite sides have a common
point in the strict interior of the triangle.

Source: Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.4.1, p. 60,
for the concurrence, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>.

Source: Roger A. Johnson, *Modern Geometry* (1929), §291 a, p. 184,
for the concurrence, <https://archive.org/details/bwb_P9-AFM-481>.

Source: Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411, April 2013,
§3.2.2, pp. 29–30, for the concurrence,
<https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf>.
-/
public theorem gergonne_point_exists
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P) :
    ∃ G_e : P, (∀ i : Fin 3, G_e ∈ line[ℝ, t.points i, t.touchpoint ∅ i]) ∧
      G_e ∈ t.interior
    := by
  have hsucc : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have hstep : ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide
  have hprev : ∀ j : Fin 3, j ≠ j + 2 := by decide
  have hpos : ∀ i, 0 < gergonneTangent t i :=
    fun i => t.semiperimeter_sub_opposite_pos i
  have htm : ∀ i j, i ≠ j → dist (t.points i) (t.touchpoint ∅ j) = gergonneTangent t i :=
    fun i j hij => t.dist_touchpoint_eq_semiperimeter_sub i j hij
  have hwpos : ∀ j, 0 < gergonneWeight t j := fun j => one_div_pos.mpr (hpos j)
  have hS : 0 < ∑ j, gergonneWeight t j := by
    rw [Fin.sum_univ_three]
    exact add_pos (add_pos (hwpos 0) (hwpos 1)) (hwpos 2)
  have hSne : (∑ j, gergonneWeight t j) ≠ 0 := hS.ne'
  have hsum : ∑ i, gergonneU t i = 1 := by
    simp only [gergonneU, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hSne
  have hall : ∀ i, gergonneU t i ∈ Set.Ioo 0 1 := by
    intro i
    rw [Set.mem_Ioo]
    constructor
    · exact div_pos (hwpos i) hS
    · simp only [gergonneU]
      rw [div_lt_one hS]
      exact Finset.single_lt_sum (hsucc i) (Finset.mem_univ i) (Finset.mem_univ _)
        (hwpos _) (fun k _ _ => (hwpos k).le)
  have hρ : ∀ j, t.touchpoint ∅ j -ᵥ t.points (j + 1)
      = gergonneRatio t j • (t.points (j + 2) -ᵥ t.touchpoint ∅ j) := by
    intro j
    obtain ⟨r, hr, hdb⟩ := (t.sbtw_touchpoint_empty (i₁ := j + 1) (i₂ := j) (i₃ := j + 2)
      (hsucc j) (hstep j) (hprev j)).mem_image_Ioo
    have h1 : t.touchpoint ∅ j -ᵥ t.points (j + 1)
        = r • (t.points (j + 2) -ᵥ t.points (j + 1)) := by
      rw [← hdb]
      exact AffineMap.lineMap_vsub_left _ _ _
    have h2 : t.points (j + 2) -ᵥ t.touchpoint ∅ j
        = (1 - r) • (t.points (j + 2) -ᵥ t.points (j + 1)) := by
      rw [← hdb]
      exact AffineMap.right_vsub_lineMap _ _ _
    have hD : dist (t.points (j + 1)) (t.touchpoint ∅ j)
        = r * dist (t.points (j + 1)) (t.points (j + 2)) := by
      rw [dist_eq_norm_vsub', h1, dist_eq_norm_vsub', norm_smul, Real.norm_eq_abs,
        abs_of_pos hr.1]
    have hD' : dist (t.touchpoint ∅ j) (t.points (j + 2))
        = (1 - r) * dist (t.points (j + 1)) (t.points (j + 2)) := by
      rw [dist_eq_norm_vsub', h2, dist_eq_norm_vsub', norm_smul, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hr.2)]
    have hDne : dist (t.points (j + 1)) (t.points (j + 2)) ≠ 0 :=
      dist_ne_zero.mpr (t.independent.injective.ne (hstep j))
    have hr1 : (1 : ℝ) - r ≠ 0 := ne_of_gt (sub_pos.mpr hr.2)
    simp only [gergonneRatio]
    rw [h1, h2, smul_smul, hD, hD']
    congr 1
    field_simp
  have htm1 : ∀ j, dist (t.points (j + 1)) (t.touchpoint ∅ j)
      = gergonneTangent t (j + 1) := fun j => htm _ _ (hsucc j)
  have htm2 : ∀ j, dist (t.touchpoint ∅ j) (t.points (j + 2))
      = gergonneTangent t (j + 2) := fun j => by
    rw [dist_comm]
    exact htm _ _ (Ne.symm (hprev j))
  have hbal : ∀ j, gergonneU t (j + 2) = gergonneRatio t j * gergonneU t (j + 1) := by
    intro j
    have hm1 : gergonneTangent t (j + 1) ≠ 0 := (hpos _).ne'
    have hm2 : gergonneTangent t (j + 2) ≠ 0 := (hpos _).ne'
    have hw1 : gergonneWeight t (j + 1) = 1 / gergonneTangent t (j + 1) := rfl
    have hw2 : gergonneWeight t (j + 2) = 1 / gergonneTangent t (j + 2) := rfl
    simp only [gergonneU, gergonneRatio, htm1 j, htm2 j, hw1, hw2]
    field_simp
  have hVS : ∀ j, Finset.univ.weightedVSubOfPoint t.points (t.points j) (gergonneU t)
      = (gergonneU t (j + 1) + gergonneU t (j + 2)) •
        (t.touchpoint ∅ j -ᵥ t.points j) := by
    intro j
    rw [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    fin_cases j
    · change gergonneU t 0 • (t.points 0 -ᵥ t.points 0) +
          gergonneU t 1 • (t.points 1 -ᵥ t.points 0) +
          gergonneU t 2 • (t.points 2 -ᵥ t.points 0)
        = (gergonneU t 1 + gergonneU t 2) • (t.touchpoint ∅ 0 -ᵥ t.points 0)
      have hρ0 : t.touchpoint ∅ 0 -ᵥ t.points 1
          = gergonneRatio t 0 • (t.points 2 -ᵥ t.touchpoint ∅ 0) := hρ 0
      have hbal0 : gergonneU t 2 = gergonneRatio t 0 * gergonneU t 1 := hbal 0
      simp only [vsub_self, smul_zero, zero_add]
      exact gergonne_cevian_vsub hρ0 hbal0
    · change gergonneU t 0 • (t.points 0 -ᵥ t.points 1) +
          gergonneU t 1 • (t.points 1 -ᵥ t.points 1) +
          gergonneU t 2 • (t.points 2 -ᵥ t.points 1)
        = (gergonneU t 2 + gergonneU t 0) • (t.touchpoint ∅ 1 -ᵥ t.points 1)
      have hρ1 : t.touchpoint ∅ 1 -ᵥ t.points 2
          = gergonneRatio t 1 • (t.points 0 -ᵥ t.touchpoint ∅ 1) := hρ 1
      have hbal1 : gergonneU t 0 = gergonneRatio t 1 * gergonneU t 2 := hbal 1
      simp only [vsub_self, smul_zero, add_zero]
      rw [add_comm]
      exact gergonne_cevian_vsub hρ1 hbal1
    · change gergonneU t 0 • (t.points 0 -ᵥ t.points 2) +
          gergonneU t 1 • (t.points 1 -ᵥ t.points 2) +
          gergonneU t 2 • (t.points 2 -ᵥ t.points 2)
        = (gergonneU t 0 + gergonneU t 1) • (t.touchpoint ∅ 2 -ᵥ t.points 2)
      have hρ2 : t.touchpoint ∅ 2 -ᵥ t.points 0
          = gergonneRatio t 2 • (t.points 1 -ᵥ t.touchpoint ∅ 2) := hρ 2
      have hbal2 : gergonneU t 1 = gergonneRatio t 2 * gergonneU t 0 := hbal 2
      simp only [vsub_self, smul_zero, add_zero]
      exact gergonne_cevian_vsub hρ2 hbal2
  refine ⟨Finset.univ.affineCombination ℝ t.points (gergonneU t), ?_, ?_⟩
  · intro i
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      (gergonneU t) t.points hsum (t.points i), hVS i]
    exact smul_vsub_vadd_mem_affineSpan_pair _ _ _
  · exact (Affine.Simplex.affineCombination_mem_interior_iff hsum).mpr hall

end Affine.Triangle
