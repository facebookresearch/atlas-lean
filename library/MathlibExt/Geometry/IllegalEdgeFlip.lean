/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import MathlibExt.Geometry.Euclidean.DiagonalFlipAngles

import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.Geometry.Euclidean.Triangle

/-!
# The in-circle criterion for an illegal triangulation edge

The minimum of the six angles along a diagonal increases upon flipping exactly when the
opposite vertex is inside the circumcircle, for crossing diagonals and an off-circle vertex.

Sources: D. M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 12,
“Maximizing Angles and Edge Flipping”; Utrecht University, *Geometric Algorithms* (2023),
“Delaunay triangulations”, the illegal-edge criterion.
-/

public section

namespace EuclideanGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem not_collinear_of_not_mem {a b c : Plane} {L : AffineSubspace ℝ Plane}
    (ha : a ∉ L) (hb : b ∈ L) (hc : c ∈ L) (hbc : b ≠ c) :
    ¬Collinear ℝ ({a, b, c} : Set Plane) := by
  intro h
  exact ha ((affineSpan_pair_le_of_mem_of_mem hb hc)
    (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbc))

private theorem crossing_not_mem {a b c d q : Plane}
    (h : ¬Collinear ℝ ({a, b, c} : Set Plane))
    (hab : Sbtw ℝ a q b) (hcd : Sbtw ℝ c q d) :
    a ∉ line[ℝ, c, d] ∧ b ∉ line[ℝ, c, d] ∧
      c ∉ line[ℝ, a, b] ∧ d ∉ line[ℝ, a, b] := by
  have hc : c ∉ line[ℝ, a, b] := fun hc ↦ h
    (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ a b)
      (right_mem_affineSpan_pair ℝ a b) hc)
  refine ⟨?_, ?_, hc, ?_⟩
  · intro ha
    have hb := AffineSubspace.right_mem_of_wbtw hab.wbtw ha hcd.wbtw.mem_affineSpan
      hab.left_ne
    exact h (collinear_triple_of_mem_affineSpan_pair ha hb (left_mem_affineSpan_pair ℝ c d))
  · intro hb
    have ha := AffineSubspace.right_mem_of_wbtw hab.symm.wbtw hb hcd.wbtw.mem_affineSpan
      hab.symm.left_ne
    exact h (collinear_triple_of_mem_affineSpan_pair ha hb (left_mem_affineSpan_pair ℝ c d))
  · intro hd
    exact hc (AffineSubspace.right_mem_of_wbtw hcd.symm.wbtw hd hab.wbtw.mem_affineSpan
      hcd.symm.left_ne)

private theorem circle_angle {a b c e q : Plane} {s : Sphere Plane}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (he : e ∈ s)
    (hn : ¬Collinear ℝ ({a, b, c} : Set Plane))
    (hab : Sbtw ℝ a q b) (hce : Sbtw ℝ c q e) :
    angle a b c = angle a e c := by
  let : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  let : Module.Oriented ℝ Plane (Fin 2) :=
    ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation⟩
  have hba := (ne₁₂_of_not_collinear hn).symm
  have hbc := ne₂₃_of_not_collinear hn
  have hea : e ≠ a := by
    intro h
    exact (crossing_not_mem hn hab hce).1
      (h ▸ right_mem_affineSpan_pair ℝ c e)
  have hsign := hab.oangle_sign_eq_of_sbtw hce
  have hnz : (oangle a b c).sign ≠ 0 := fun h ↦ hn
    (oangle_sign_eq_zero_iff_collinear.mp h)
  have heq := (Real.Angle.two_zsmul_eq_iff_eq hnz hsign.symm).mp
    (s.two_zsmul_oangle_eq ha hb he hc hba hbc hea hce.left_ne_right.symm)
  rw [angle_eq_abs_oangle_toReal hba.symm hbc.symm,
    angle_eq_abs_oangle_toReal hea.symm hce.left_ne_right, heq]

private theorem chord_comparisons {a b c d q : Plane} {s : Sphere Plane}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hn : ¬Collinear ℝ ({a, b, c} : Set Plane))
    (hab : Sbtw ℝ a q b) (hcd : Sbtw ℝ c q d)
    (hoff : dist d s.center ≠ s.radius) :
    (angle a b c < angle a d c ↔ dist d s.center < s.radius) ∧
      (angle a b d < angle a c d ↔ dist d s.center < s.radius) := by
  let e := s.secondInter c (q -ᵥ c)
  have he : e ∈ s := (s.secondInter_mem _).mpr hc
  have hqi : dist q s.center < s.radius := by
    simpa only [dist_comm] using s.dist_center_lt_radius_of_sbtw ha hb hab
  have hce : Sbtw ℝ c q e := s.sbtw_secondInter hc hqi
  have hnot := crossing_not_mem hn hab hcd
  have hcL : c ∈ line[ℝ, c, d] := left_mem_affineSpan_pair ℝ c d
  have hdL : d ∈ line[ℝ, c, d] := right_mem_affineSpan_pair ℝ c d
  have heL : e ∈ line[ℝ, c, d] := AffineSubspace.right_mem_of_wbtw hce.wbtw hcL
    hcd.wbtw.mem_affineSpan hce.left_ne
  have hde : d ≠ e := by
    intro h
    exact hoff (h ▸ mem_sphere.mp he)
  have hnade := not_collinear_of_not_mem hnot.1 hdL heL hde
  have hnbde := not_collinear_of_not_mem hnot.2.1 hdL heL hde
  have hnabe : ¬Collinear ℝ ({a, b, e} : Set Plane) := by
    have hset : ({a, b, e} : Set Plane) = {e, a, b} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset]
    exact not_collinear_of_not_mem (crossing_not_mem hn hab hce).2.2.2
      (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b) hab.left_ne_right
  have heq₁ := circle_angle ha hb hc he hn hab hce
  have heq₂ := circle_angle ha hb he hc hnabe hab hce.symm
  by_cases hi : dist d s.center < s.radius
  · have hcde : Sbtw ℝ c d e := sbtw_of_collinear_of_dist_center_lt_radius
      (collinear_triple_of_mem_affineSpan_pair hcL hdL heL) hc hi he hce.left_ne_right
    have hp₁ : 0 < angle d a e := angle_pos_of_not_collinear (by
      simpa only [Set.insert_comm] using hnade)
    have hp₂ : 0 < angle d b e := angle_pos_of_not_collinear (by
      simpa only [Set.insert_comm] using hnbde)
    have hext := exterior_angle_eq_angle_add_angle c hcde (p₃ := a)
    rw [hcde.symm.angle_eq_right a, ← heq₁] at hext
    have hsplit := angle_add_angle_eq_of_sbtw (p := b) (hcde.trans_left_right hcd)
    rw [hab.symm.angle_eq_left d, hab.symm.angle_eq_left e, heq₂,
      ← hcde.angle_eq_right a] at hsplit
    exact ⟨iff_of_true (by linarith only [hext, hp₁]) hi,
      iff_of_true (by linarith only [hsplit, hp₂]) hi⟩
  · have hray := hcd.wbtw.sameRay_vsub_left.symm.trans hce.wbtw.sameRay_vsub_left
      (fun h ↦ False.elim (hcd.ne_left (vsub_eq_zero_iff_eq.mp h)))
    obtain hcde | hced := wbtw_total_of_sameRay_vsub_left hray
    · exact False.elim (hi (by
        simpa only [dist_comm] using s.dist_center_lt_radius_of_sbtw hc he
          ⟨hcde, hcd.left_ne_right.symm, hde⟩))
    · have hced : Sbtw ℝ c e d := ⟨hced, hce.left_ne_right.symm, hde.symm⟩
      have hext := exterior_angle_eq_angle_add_angle c hced (p₃ := a)
      rw [hced.symm.angle_eq_right a, ← heq₁] at hext
      have hsplit := angle_add_angle_eq_of_sbtw (p := b) (hced.trans_left_right hce)
      rw [hab.symm.angle_eq_left e, hab.symm.angle_eq_left d, heq₂,
        hced.angle_eq_right a] at hsplit
      exact ⟨iff_of_false (by linarith only [hext, angle_nonneg e a d]) hi,
        iff_of_false (by linarith only [hsplit, angle_nonneg e b d]) hi⟩

/-- Write `a`, `b`, `c` for the vertices of a nondegenerate triangle in the Euclidean plane.
Suppose that `ab` and `cd` meet in their relative interiors (the diagonals of the convex
quadrilateral in cyclic order `a,c,b,d`), and that `d` is not on the circumcircle of `abc`.
Flipping `ab` to `cd` strictly increases the minimum of the six triangle angles if and only if
`d` lies strictly inside that circumcircle.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 12,
“Maximizing Angles and Edge Flipping”; Utrecht University, *Geometric Algorithms* (2023),
“Delaunay triangulations”, the illegal-edge criterion. -/
public theorem diagonalMinAngle_lt_flip_iff_inside_circumcircle
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : EuclideanSpace ℝ (Fin 2))
    (hcross : (openSegment ℝ (t.points 0) (t.points 1) ∩ openSegment ℝ (t.points 2) d).Nonempty)
    (hoff : dist d t.circumcenter ≠ t.circumradius) :
    diagonalMinAngle (t.points 0) (t.points 1) (t.points 2) d <
        diagonalMinAngle (t.points 2) d (t.points 0) (t.points 1) ↔
      dist d t.circumcenter < t.circumradius := by
  let a := t.points 0
  let b := t.points 1
  let c := t.points 2
  have hn : ¬Collinear ℝ ({a, b, c} : Set Plane) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp t.independent
  have hcdne : c ≠ d := by
    intro h
    exact hoff (h ▸ t.dist_circumcenter_eq_circumradius 2)
  obtain ⟨q, hqab, hqcd⟩ := hcross
  rw [openSegment_eq_image_lineMap] at hqab hqcd
  have hab : Sbtw ℝ a q b := sbtw_iff_mem_image_Ioo_and_ne.mpr
    ⟨hqab, ne₁₂_of_not_collinear hn⟩
  have hcd : Sbtw ℝ c q d := sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨hqcd, hcdne⟩
  have hcmp : (angle a b c < angle a d c ↔ dist d t.circumcenter < t.circumradius) ∧
      (angle a b d < angle a c d ↔ dist d t.circumcenter < t.circumradius) :=
    chord_comparisons (t.mem_circumsphere 0) (t.mem_circumsphere 1)
    (t.mem_circumsphere 2) hn hab hcd hoff
  have hcmp' : (angle b a c < angle b d c ↔ dist d t.circumcenter < t.circumradius) ∧
      (angle b a d < angle b c d ↔ dist d t.circumcenter < t.circumradius) :=
    chord_comparisons (t.mem_circumsphere 1) (t.mem_circumsphere 0)
    (t.mem_circumsphere 2) (by simpa only [Set.insert_comm] using hn) hab.symm hcd hoff
  have addA := angle_add_angle_eq_of_sbtw_of_sameRay hcd hab.wbtw.sameRay_vsub_left
    (ne₁₂_of_not_collinear hn).symm
  have addB := angle_add_angle_eq_of_sbtw_of_sameRay hcd hab.symm.wbtw.sameRay_vsub_left
    (ne₁₂_of_not_collinear hn)
  have addC := angle_add_angle_eq_of_sbtw_of_sameRay hab hcd.wbtw.sameRay_vsub_left hcdne.symm
  have addD := angle_add_angle_eq_of_sbtw_of_sameRay hab hcd.symm.wbtw.sameRay_vsub_left hcdne
  rw [angle_comm c a b] at addA
  rw [angle_comm c b a] at addB
  rw [angle_comm a c d] at addC
  rw [angle_comm a d c] at addD
  have hA₀ : 0 < angle b a c := angle_pos_of_not_collinear (by
    simpa only [Set.insert_comm] using hn)
  have hB₀ : 0 < angle a b c := angle_pos_of_not_collinear hn
  let m := diagonalMinAngle a b c d
  let n := diagonalMinAngle c d a b
  have hmA : m ≤ angle b a c := (min_le_left _ _).trans (min_le_left _ _)
  have hmB : m ≤ angle a b c :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmD : m ≤ angle b a d := (min_le_right _ _).trans (min_le_left _ _)
  have hmE : m ≤ angle a b d :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hnC₁ : n ≤ angle d c a := (min_le_left _ _).trans (min_le_left _ _)
  have hnF₁ : n ≤ angle c d a :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hnC₂ : n ≤ angle d c b := (min_le_right _ _).trans (min_le_left _ _)
  have hnF₂ : n ≤ angle c d b :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  change m < n ↔ dist d t.circumcenter < t.circumradius
  constructor
  · intro h
    by_contra hi
    have hc₁ : angle a d c ≤ angle a b c := le_of_not_gt fun h ↦ hi (hcmp.1.mp h)
    have hc₂ : angle a c d ≤ angle a b d := le_of_not_gt fun h ↦ hi (hcmp.2.mp h)
    have hc₃ : angle b d c ≤ angle b a c := le_of_not_gt fun h ↦ hi (hcmp'.1.mp h)
    have hc₄ : angle b c d ≤ angle b a d := le_of_not_gt fun h ↦ hi (hcmp'.2.mp h)
    have hnA : n ≤ angle b a c := hnF₂.trans (by
      simpa only [angle_comm b d c] using hc₃)
    have hnB : n ≤ angle a b c := hnF₁.trans (by
      simpa only [angle_comm a d c] using hc₁)
    have hnC : n ≤ angle a c b := by
      linarith only [hnC₁, addC, angle_nonneg d c b]
    have hnD : n ≤ angle b a d := hnC₂.trans (by
      simpa only [angle_comm b c d] using hc₄)
    have hnE : n ≤ angle a b d := hnC₁.trans (by
      simpa only [angle_comm a c d] using hc₂)
    have hnF : n ≤ angle a d b := by
      linarith only [hnF₁, addD, angle_nonneg c d b]
    have hnm : n ≤ m := by
      dsimp [m, diagonalMinAngle, leastVertexAngle]
      simp only [le_min_iff]
      exact ⟨⟨hnA, hnB, hnC⟩, hnD, hnE, hnF⟩
    exact (not_lt_of_ge hnm) h
  · intro hi
    dsimp [n, diagonalMinAngle, leastVertexAngle]
    simp only [lt_min_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simpa only [angle_comm a c d] using hmE.trans_lt (hcmp.2.mpr hi)
    · simpa only [angle_comm a d c] using hmB.trans_lt (hcmp.1.mpr hi)
    · linarith only [addA, hmD, hA₀]
    · simpa only [angle_comm b c d] using hmD.trans_lt (hcmp'.2.mpr hi)
    · simpa only [angle_comm b d c] using hmA.trans_lt (hcmp'.1.mpr hi)
    · linarith only [addB, hmE, hB₀]

end EuclideanGeometry
