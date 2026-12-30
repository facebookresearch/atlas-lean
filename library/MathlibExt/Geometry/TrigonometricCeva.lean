/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Triangle
import MathlibExt.Geometry.Affine.CevaConverse

/-!
# Trigonometric form of Ceva's theorem

In a two-dimensional real Euclidean affine space, the cevian segments of a nondegenerate
triangle through strictly interior side points are concurrent if and only if the products of
the sines of the two cyclic triples of angles at the vertices agree. The sine products are
related to the side ratios of Ceva's theorem by computing, for each cevian, the sines of the
angles it makes with the two sides through its vertex. Every cevian lies in the closed
triangle, any two cevians meet, and no two cevian lines are parallel.

## Main results

* `MathlibExt.Geometry.TrigonometricCevaWanted.trigonometric_ceva`: the trigonometric form of
  Ceva's theorem.

## References

* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 5.1.2, p. 42,
  <https://kskedlaya.org/geometryunbound/gu-060118.pdf>.
* Roger A. Johnson, *Modern Geometry* (1929), §216, p. 147,
  <https://archive.org/details/bwb_P9-AFM-481>.
* Alexander Bogomolny, *Trigonometric Form of Ceva's Theorem*, accessed 2026-11-30,
  <https://www.cut-the-knot.org/triangle/TrigCeva.shtml>.
-/

@[expose] public section

set_option autoImplicit false

open scoped Affine BigOperators EuclideanGeometry

namespace MathlibExt.Geometry.TrigonometricCevaWanted

private theorem idx_add1_ne : ∀ i : Fin 3, i + 1 ≠ i := by decide

private theorem idx_add2_ne : ∀ i : Fin 3, i + 2 ≠ i := by decide

private theorem idx_sh1 : ∀ i : Fin 3, (i + 1) + 1 = i + 2 := by decide

private theorem idx_sh2 : ∀ i : Fin 3, (i + 1) + 2 = i := by decide

private theorem idx_sh3 : ∀ i : Fin 3, (i + 2) + 1 = i := by decide

private theorem idx_cases : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide

private theorem sideParam {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2))) (i : Fin 3) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) r := by
  obtain ⟨⟨r, hr, h⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp (hd i)
  exact ⟨r, hr, h.symm⟩

private theorem vertNe {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) {i j : Fin 3}
    (hij : i ≠ j) : t.points i ≠ t.points j :=
  t.independent.injective.ne hij

private theorem wExp {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) (i : Fin 3) :
    d i -ᵥ t.points i
      = (1 - r i) • (t.points (i + 1) -ᵥ t.points i)
        + (r i) • (t.points (i + 2) -ᵥ t.points i) := by
  rw [hdr i, AffineMap.lineMap_vsub, AffineMap.lineMap_apply_module]

private theorem dSuccVSub {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    d (i + 1) -ᵥ t.points i
      = (1 - r (i + 1)) • (t.points (i + 2) -ᵥ t.points i) := by
  have hdi1 := hdr (i + 1)
  rw [idx_sh1 i, idx_sh2 i] at hdi1
  rw [hdi1, AffineMap.lineMap_vsub, AffineMap.lineMap_apply_module, vsub_self,
    smul_zero, add_zero]

private theorem cevianMeetPair {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    ∃ q : P, Wbtw ℝ (t.points i) q (d i) ∧ Wbtw ℝ (t.points (i + 1)) q (d (i + 1)) := by
  set Dd : ℝ := 1 - r (i + 1) + r i * r (i + 1) with hDd_def
  set tt : ℝ := (1 - r (i + 1)) / Dd with htt_def
  set ss : ℝ := (r i) / Dd with hss_def
  have hDd : 0 < Dd := by
    rw [hDd_def]
    exact add_pos (sub_pos.mpr (hr (i + 1)).2) (mul_pos (hr i).1 (hr (i + 1)).1)
  have hDd' : Dd ≠ 0 := hDd.ne'
  have htt : tt ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [htt_def]
    refine ⟨div_pos (sub_pos.mpr (hr (i + 1)).2) hDd, ?_⟩
    rw [div_lt_one hDd]
    linarith [hDd_def, mul_pos (hr i).1 (hr (i + 1)).1]
  have hss : ss ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hss_def]
    refine ⟨div_pos (hr i).1 hDd, ?_⟩
    rw [div_lt_one hDd, hDd_def]
    have hpos : (0 : ℝ) < (1 - r i) * (1 - r (i + 1)) :=
      mul_pos (sub_pos.mpr (hr i).2) (sub_pos.mpr (hr (i + 1)).2)
    linarith [hpos]
  have e1 : tt * (1 - r i) = 1 - ss := by
    rw [htt_def, hss_def]
    field_simp
    rw [hDd_def]
    ring
  have e2 : tt * (r i) = ss * (1 - r (i + 1)) := by
    rw [htt_def, hss_def]
    field_simp
  have hw0 := wExp t d r hdr i
  have hDj := dSuccVSub t d r hdr i
  refine ⟨AffineMap.lineMap (t.points i) (d i) tt, ?_, ?_⟩
  · exact wbtw_lineMap_iff.mpr (Or.inr ⟨htt.1.le, htt.2.le⟩)
  · have hq : AffineMap.lineMap (t.points i) (d i) tt -ᵥ t.points i
        = tt • ((1 - r i) • (t.points (i + 1) -ᵥ t.points i)
          + (r i) • (t.points (i + 2) -ᵥ t.points i)) := by
      rw [AffineMap.lineMap_vsub_left, hw0]
    have hR : AffineMap.lineMap (t.points (i + 1)) (d (i + 1)) ss -ᵥ t.points i
        = (1 - ss) • (t.points (i + 1) -ᵥ t.points i)
          + ss • ((1 - r (i + 1)) • (t.points (i + 2) -ᵥ t.points i)) := by
      rw [AffineMap.lineMap_vsub, hDj, AffineMap.lineMap_apply_module]
    have hEq : AffineMap.lineMap (t.points i) (d i) tt -ᵥ t.points i
        = AffineMap.lineMap (t.points (i + 1)) (d (i + 1)) ss -ᵥ t.points i := by
      rw [hq, hR, smul_add, smul_smul, smul_smul, e1, e2]
      module
    have heq : AffineMap.lineMap (t.points i) (d i) tt
        = AffineMap.lineMap (t.points (i + 1)) (d (i + 1)) ss :=
      vsub_left_injective _ hEq
    rw [heq]
    exact wbtw_lineMap_iff.mpr (Or.inr ⟨hss.1.le, hss.2.le⟩)

private theorem normProdEq {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) :
    ∏ i, ‖t.points (i + 1) -ᵥ t.points i‖
      = ∏ i, ‖t.points (i + 2) -ᵥ t.points i‖ := by
  have hN : ∀ x y : P, ‖x -ᵥ y‖ = ‖y -ᵥ x‖ := by
    intro x y
    rw [← neg_vsub_eq_vsub_rev, norm_neg]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have e1 : (0 : Fin 3) + 1 = 1 := by decide
  have e2 : (1 : Fin 3) + 1 = 2 := by decide
  have e3 : (2 : Fin 3) + 1 = 0 := by decide
  have e4 : (0 : Fin 3) + 2 = 2 := by decide
  have e5 : (1 : Fin 3) + 2 = 0 := by decide
  have e6 : (2 : Fin 3) + 2 = 1 := by decide
  rw [e1, e2, e3, e4, e5, e6, hN (t.points 2) (t.points 0),
    hN (t.points 0) (t.points 1), hN (t.points 1) (t.points 2)]
  ring

private theorem cevianMeet {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) :
    Pairwise (fun i j => ∃ q : P,
      Wbtw ℝ (t.points i) q (d i) ∧ Wbtw ℝ (t.points j) q (d j)) := by
  intro i j hij
  have hcases : j = i + 1 ∨ j = i + 2 := by
    rcases idx_cases i j with hj | hj | hj
    · exact absurd hj.symm hij
    · exact Or.inl hj
    · exact Or.inr hj
  rcases hcases with rfl | rfl
  · exact cevianMeetPair t d r hr hdr i
  · obtain ⟨q, h1, h2⟩ := cevianMeetPair t d r hr hdr (i + 2)
    rw [idx_sh3 i] at h2
    exact ⟨q, h2, h1⟩

private theorem sideLineMeet {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) {i j l : Fin 3}
    (hil : i ≠ l) {q : P}
    (h₁ : q ∈ line[ℝ, t.points i, t.points j])
    (h₂ : q ∈ line[ℝ, t.points j, t.points l]) : q = t.points j := by
  have hs : ({i, j} : Set (Fin 3)) ∩ {j, l} = {j} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  have hm : q ∈ affineSpan ℝ (t.points '' (({i, j} : Set (Fin 3)) ∩ {j, l})) := by
    rw [← t.independent.inf_affineSpan_eq_affineSpan_inter]
    change (q ∈ affineSpan ℝ (t.points '' {i, j})) ∧ (q ∈ affineSpan ℝ (t.points '' {j, l}))
    exact ⟨by simpa only [Set.image_insert_eq, Set.image_singleton] using h₁,
      by simpa only [Set.image_insert_eq, Set.image_singleton] using h₂⟩
  rwa [hs, Set.image_singleton, AffineSubspace.mem_affineSpan_singleton] at hm

private theorem cevianFootNotMem {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2)))
    {i j : Fin 3} (hij : i ≠ j) : d i ∉ line[ℝ, t.points i, t.points j] := by
  intro hdi
  have hside := (hd i).1.mem_affineSpan
  obtain rfl | rfl := (idx_cases i j).resolve_left hij.symm
  · exact (hd i).2.1 (sideLineMeet t (idx_add2_ne i).symm hdi hside)
  · rw [AffineSubspace.affineSpan_pair_comm] at hside
    exact (hd i).2.2 (sideLineMeet t (idx_add1_ne i).symm hdi hside)

private theorem angleMem {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2)))
    (i : Fin 3) :
    ∠ (t.points (i + 2)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi ∧
      ∠ (t.points (i + 1)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)) ∧
      0 < Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) := by
  have h (j : Fin 3) (hij : i ≠ j) : ¬Collinear ℝ {t.points j, t.points i, d i} := fun hc =>
    cevianFootNotMem t d hd hij
      (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (vertNe t hij))
  have h2 := h _ (idx_add2_ne i).symm
  have h1 := h _ (idx_add1_ne i).symm
  exact ⟨⟨EuclideanGeometry.angle_pos_of_not_collinear h2,
      EuclideanGeometry.angle_lt_pi_of_not_collinear h2⟩,
    ⟨EuclideanGeometry.angle_pos_of_not_collinear h1,
      EuclideanGeometry.angle_lt_pi_of_not_collinear h1⟩,
    EuclideanGeometry.sin_pos_of_not_collinear h2, EuclideanGeometry.sin_pos_of_not_collinear h1⟩

private theorem sineEq {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2)))
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i : Fin 3) :
    (r i) * (‖t.points (i + 2) -ᵥ t.points i‖
        * Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)))
      = (1 - r i) * (‖t.points (i + 1) -ᵥ t.points i‖
        * Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))) := by
  have h1 := EuclideanGeometry.law_sin (d i) (t.points i) (t.points (i + 1))
  have h2 := EuclideanGeometry.law_sin (d i) (t.points i) (t.points (i + 2))
  have hsin : Real.sin (∠ (t.points (i + 2)) (d i) (t.points i))
      = Real.sin (∠ (t.points (i + 1)) (d i) (t.points i)) := by
    rw [EuclideanGeometry.angle_comm, EuclideanGeometry.angle_comm (t.points (i + 1)),
      ← Real.sin_pi_sub, ← EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (t.points i)
        (hd i).angle₁₂₃_eq_pi, add_sub_cancel_right]
  have hd1 : dist (t.points (i + 1)) (d i)
      = r i * dist (t.points (i + 1)) (t.points (i + 2)) := by
    rw [hdr i, dist_left_lineMap, Real.norm_of_nonneg (hr i).1.le]
  have hd2 : dist (t.points (i + 2)) (d i)
      = (1 - r i) * dist (t.points (i + 1)) (t.points (i + 2)) := by
    rw [hdr i, dist_right_lineMap, Real.norm_of_nonneg (sub_nonneg.mpr (hr i).2.le)]
  rw [EuclideanGeometry.angle_comm, dist_comm, dist_eq_norm_vsub V, hd1] at h1
  rw [EuclideanGeometry.angle_comm, dist_comm, dist_eq_norm_vsub V, hsin, hd2] at h2
  linear_combination r i * h2 - (1 - r i) * h1

private theorem cevianLineNe {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2)))
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i))
    (i j : Fin 3) (hij : i ≠ j) :
    ¬ (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j]) := by
  intro hpar
  obtain ⟨q, hqi, hqj⟩ := cevianMeet t d r hr hdr hij
  have hqi' : q ∈ line[ℝ, t.points i, d i] := hqi.mem_affineSpan
  have hqj' : q ∈ line[ℝ, t.points j, d j] := hqj.mem_affineSpan
  have hL : line[ℝ, t.points i, d i] = line[ℝ, t.points j, d j] :=
    (AffineSubspace.eq_iff_direction_eq_of_mem hqi' hqj').2 hpar.direction_eq
  have hp : t.points j ∈ line[ℝ, t.points i, d i] := by
    rw [hL]
    exact left_mem_affineSpan_pair _ _ _
  have he : line[ℝ, t.points i, t.points j] = line[ℝ, t.points i, d i] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hp
      (vertNe t hij)
  apply cevianFootNotMem t d hd hij
  rw [he]
  exact right_mem_affineSpan_pair _ _ _

private theorem cevianLineNePair {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2)))
    (r : Fin 3 → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (hdr : ∀ i, d i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) :
    Pairwise (fun i j =>
      ¬ (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j])) := by
  intro i j hij
  exact cevianLineNe t d hd r hr hdr i j hij

private theorem lineMeetUnique {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {a b a' b' q q' : P}
    (h : ¬(line[ℝ, a, b]).Parallel (line[ℝ, a', b']))
    (hq : q ∈ line[ℝ, a, b]) (hq₂ : q ∈ line[ℝ, a', b'])
    (hq' : q' ∈ line[ℝ, a, b]) (hq'₂ : q' ∈ line[ℝ, a', b']) : q = q' := by
  by_contra hne
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hq hq' hne,
    ← affineSpan_pair_eq_of_mem_of_mem_of_ne hq₂ hq'₂ hne] at h
  exact h (.refl _)

private theorem cevianMemClosed {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2)))
    (i : Fin 3) (q : P) (hq : Wbtw ℝ (t.points i) q (d i)) : q ∈ t.closedInterior := by
  let e := (AffineEquiv.vaddConst ℝ (t.points i)).symm
  have he : Function.Injective e.toAffineMap := e.injective
  have hc : Convex ℝ (e.toAffineMap '' t.closedInterior) := by
    rw [← t.closedInterior_map he, ← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hmem {x y z : P} (hx : x ∈ t.closedInterior) (hz : z ∈ t.closedInterior)
      (h : Wbtw ℝ x y z) : y ∈ t.closedInterior :=
    he.mem_set_image.mp (hc.segment_subset (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hz)
      (h.map e.toAffineMap).mem_segment)
  have hv := t.point_mem_closedInterior
  exact hmem (hv i) (hmem (hv _) (hv _) (hd i).1) hq

/-- **Trigonometric form of Ceva's theorem, with no dimension hypothesis.** In a real
Euclidean affine space, let `t` be a nondegenerate triangle and let each `d i` lie strictly
between `t.points (i + 1)` and `t.points (i + 2)`. The three cevian segments have a common
point if and only if the products of the sines of the two cyclic triples of angles are
equal, with the same angle ranges, sine positivity, quotient form, closed-triangle
membership, pairwise meeting and nonparallelism conclusions as
`MathlibExt.Geometry.TrigonometricCevaWanted.trigonometric_ceva`. No hypothesis on
`Module.finrank ℝ V` is needed. -/
private theorem trigonometric_ceva_of_sbtw
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2))) :
    let α (i : Fin 3) := ∠ (t.points (i + 2)) (t.points i) (d i)
    let β (i : Fin 3) := ∠ (t.points (i + 1)) (t.points i) (d i)
    (∀ i, α i ∈ Set.Ioo 0 Real.pi ∧ β i ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (α i) ∧ 0 < Real.sin (β i)) ∧
    ((∃ q : P, ∀ i, Wbtw ℝ (t.points i) q (d i)) ↔
      ∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ∧
    ((∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ↔
      ∏ i, Real.sin (α i) / Real.sin (β i) = 1) ∧
    (∀ (i : Fin 3) (q : P), Wbtw ℝ (t.points i) q (d i) →
      q ∈ t.closedInterior) ∧
    Pairwise (fun i j => ∃ q : P,
      Wbtw ℝ (t.points i) q (d i) ∧ Wbtw ℝ (t.points j) q (d j)) ∧
    Pairwise (fun i j =>
      ¬ (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j]))
    := by
  choose r hr hdr using fun i => sideParam t d hd i
  have hAng : ∀ i, ∠ (t.points (i + 2)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi ∧
      ∠ (t.points (i + 1)) (t.points i) (d i) ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)) ∧
      0 < Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) :=
    fun i => angleMem t d hd i
  have hMeet := cevianMeet t d r hr hdr
  have hNe := cevianLineNePair t d hd r hr hdr
  have hNorm := normProdEq t
  have hProdEq : (∏ i, r i) * ((∏ i, ‖t.points (i + 2) -ᵥ t.points i‖)
      * ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)))
      = (∏ i, (1 - r i)) * ((∏ i, ‖t.points (i + 1) -ᵥ t.points i‖)
        * ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))) := by
    have h : (∏ i, (r i) * (‖t.points (i + 2) -ᵥ t.points i‖
        * Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))))
        = ∏ i, ((1 - r i) * (‖t.points (i + 1) -ᵥ t.points i‖
          * Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)))) :=
      Finset.prod_congr rfl (fun i _ => sineEq t d hd r hr hdr i)
    simpa [Finset.prod_mul_distrib, mul_assoc] using h
  have hFwd : (∃ q : P, ∀ i, Wbtw ℝ (t.points i) q (d i)) →
      ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        = ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) := by
    rintro ⟨q, hq⟩
    have hmem : ∀ i, q ∈ line[ℝ, t.points i,
        AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)] := by
      intro i
      rw [← hdr i]
      exact (hq i).mem_affineSpan
    have hCeva := Affine.Triangle.prod_eq_prod_one_sub_of_mem_line_point_lineMap hmem
    have hXne : ∏ i, (1 - r i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun i _ => sub_ne_zero.mpr (hr i).2.ne')
    have hYne : ∏ i, ‖t.points (i + 1) -ᵥ t.points i‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => norm_ne_zero_iff.mpr
        (vsub_ne_zero.mpr (vertNe t (idx_add1_ne i))))
    rw [hCeva, ← hNorm] at hProdEq
    have hCan : ((∏ i, (1 - r i)) * ∏ i, ‖t.points (i + 1) -ᵥ t.points i‖)
        * ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        = ((∏ i, (1 - r i)) * ∏ i, ‖t.points (i + 1) -ᵥ t.points i‖)
        * ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) := by
      rw [mul_assoc, mul_assoc]
      exact hProdEq
    exact mul_left_cancel₀ (mul_ne_zero hXne hYne) hCan
  have hBwd : (∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        = ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))) →
      ∃ q : P, ∀ i, Wbtw ℝ (t.points i) q (d i) := by
    intro hSeq
    have hVne : ∏ i, ‖t.points (i + 2) -ᵥ t.points i‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => norm_ne_zero_iff.mpr
        (vsub_ne_zero.mpr (vertNe t (idx_add2_ne i))))
    have hAne : ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => ((hAng i).2.2.1).ne')
    have hK : (∏ i, ‖t.points (i + 1) -ᵥ t.points i‖)
          * ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))
        = (∏ i, ‖t.points (i + 2) -ᵥ t.points i‖)
          * ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i)) := by
      rw [hNorm, hSeq]
    rw [hK] at hProdEq
    have hProd : ∏ i, r i = ∏ i, (1 - r i) :=
      mul_right_cancel₀ (mul_ne_zero hVne hAne) hProdEq
    have hr0 : ∀ i, r i ≠ 0 := fun i => (hr i).1.ne'
    have hr1 : ∀ i, r i ≠ 1 := fun i => (hr i).2.ne
    obtain ⟨q, hq⟩ | hPar := Affine.Triangle.ceva_converse_of_prod_eq t r hr0 hr1 hProd
    · have hqi : ∀ i, q ∈ line[ℝ, t.points i, d i] := by
        intro i
        rw [hdr i]
        exact hq i
      obtain ⟨q01, h01a, h01b⟩ := hMeet (by decide : (0 : Fin 3) ≠ 1)
      obtain ⟨q12, h12a, h12b⟩ := hMeet (by decide : (1 : Fin 3) ≠ 2)
      have hq01eq : q = q01 := lineMeetUnique (hNe (by decide : (0 : Fin 3) ≠ 1))
        (hqi 0) (hqi 1) (h01a.mem_affineSpan) (h01b.mem_affineSpan)
      have hq12eq : q = q12 := lineMeetUnique (hNe (by decide : (1 : Fin 3) ≠ 2))
        (hqi 1) (hqi 2) (h12a.mem_affineSpan) (h12b.mem_affineSpan)
      refine ⟨q, fun i => ?_⟩
      fin_cases i
      · rw [hq01eq]
        exact h01a
      · rw [hq01eq]
        exact h01b
      · rw [hq12eq]
        exact h12b
    · have hPar0 : (line[ℝ, t.points 0, d 0]).Parallel
          (line[ℝ, t.points 1, d 1]) := by
        rw [hdr 0, hdr 1]
        exact hPar (by decide : (0 : Fin 3) ≠ 1)
      exact absurd hPar0 (hNe (by decide : (0 : Fin 3) ≠ 1))
  have hC : (∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        = ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i))) ↔
      ∏ i, Real.sin (∠ (t.points (i + 2)) (t.points i) (d i))
        / Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) = 1 := by
    have hBne : ∏ i, Real.sin (∠ (t.points (i + 1)) (t.points i) (d i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => ((hAng i).2.2.2).ne')
    rw [Finset.prod_div_distrib, div_eq_one_iff_eq hBne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => hAng i
  · exact ⟨hFwd, hBwd⟩
  · exact hC
  · exact fun i q hq => cevianMemClosed t d hd i q hq
  · exact hMeet
  · exact hNe

/-- **Trigonometric form of Ceva's theorem.** In a two-dimensional real Euclidean affine
space, let `t` be a nondegenerate triangle and let each `d i` lie strictly between
`t.points (i + 1)` and `t.points (i + 2)`. Its three cevian segments have a common point
if and only if the products of the sines of the two cyclic triples of angles are equal.
With `A = t.points 0`, `B = t.points 1`, `C = t.points 2`, and
`D = d 0`, `E = d 1`, `F = d 2`, these triples are `CAD`, `ABE`, `BCF` and
`BAD`, `CBE`, `ACF`, respectively; the middle point is the angle's vertex.

All six angles belong to `(0, π)` and have positive sines. The sine identity is equivalent
to the product of the three corresponding sine quotients being one. Every cevian segment
lies in the closed triangle, any two distinct cevians meet within their segments, and their
lines are not parallel.

Sources: Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006,
Fact 5.1.2, p. 42, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>;
Roger A. Johnson, *Modern Geometry* (1929), §216, p. 147,
<https://archive.org/details/bwb_P9-AFM-481>; Alexander Bogomolny,
*Trigonometric Form of Ceva's Theorem*, accessed 2026-11-30,
<https://www.cut-the-knot.org/triangle/TrigCeva.shtml>. -/
public theorem trigonometric_ceva
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (t : Affine.Triangle ℝ P) (d : Fin 3 → P)
    (hd : ∀ i, Sbtw ℝ (t.points (i + 1)) (d i) (t.points (i + 2))) :
    let α (i : Fin 3) := ∠ (t.points (i + 2)) (t.points i) (d i)
    let β (i : Fin 3) := ∠ (t.points (i + 1)) (t.points i) (d i)
    (∀ i, α i ∈ Set.Ioo 0 Real.pi ∧ β i ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.sin (α i) ∧ 0 < Real.sin (β i)) ∧
    ((∃ q : P, ∀ i, Wbtw ℝ (t.points i) q (d i)) ↔
      ∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ∧
    ((∏ i, Real.sin (α i) = ∏ i, Real.sin (β i)) ↔
      ∏ i, Real.sin (α i) / Real.sin (β i) = 1) ∧
    (∀ (i : Fin 3) (q : P), Wbtw ℝ (t.points i) q (d i) →
      q ∈ t.closedInterior) ∧
    Pairwise (fun i j => ∃ q : P,
      Wbtw ℝ (t.points i) q (d i) ∧ Wbtw ℝ (t.points j) q (d j)) ∧
    Pairwise (fun i j =>
      ¬ (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j]))
    := by
  exact trigonometric_ceva_of_sbtw t d hd

end MathlibExt.Geometry.TrigonometricCevaWanted
