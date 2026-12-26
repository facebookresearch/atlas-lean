/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Projection
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint

import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths

/-!
# The incircle touch chord and a projection to an angle bisector

The perpendicular from `B` to the incenter line through `C` meets it on the line through the two
incircle touchpoints adjacent to `A`. The proof uses the normalized side directions at `C` and
signed affine coordinates at `A`, so it does not require the foot to lie on the touch segment.

* Yufei Zhao, [*Lemmas in Euclidean Geometry*](https://yufeizhao.com/olympiad/geolemmas.pdf),
  Lemma 8 (PDF p. 8). The proof here is analytic rather than the source's angle chase.
-/

open AffineSubspace EuclideanGeometry
open scoped Affine BigOperators RealInnerProductSpace

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem lineMap_vsub_reference (p q o : P) (r : ℝ) :
    AffineMap.lineMap p q r -ᵥ o = (1 - r) • (p -ᵥ o : V) + r • (q -ᵥ o : V) := by
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right q p o]
  module

private theorem midpoint_vsub_reference (p q o : P) :
    midpoint ℝ p q -ᵥ o = (1 / 2 : ℝ) • (p -ᵥ o : V) + (1 / 2 : ℝ) • (q -ᵥ o : V) := by
  simpa only [invOf_eq_inv, one_div] using (midpoint_vsub (R := ℝ) p q o)

private theorem vsub_eq_dist_ratio_smul_of_sbtw {p x q : P} (h : Sbtw ℝ p x q) :
    x -ᵥ p = (dist p x / dist p q) • (q -ᵥ p : V) := by
  obtain ⟨r, hr, hx⟩ := h.mem_image_Ioo
  have hpq : dist p q ≠ 0 := (dist_pos.mpr h.left_ne_right).ne'
  have hd : dist p x = r * dist p q := by
    rw [← hx, dist_comm p (AffineMap.lineMap p q r), dist_eq_norm_vsub V,
      AffineMap.lineMap_apply, vadd_vsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1.le,
      ← dist_eq_norm_vsub V, dist_comm q p]
  rw [hd, mul_div_cancel_right₀ _ hpq, ← hx, AffineMap.lineMap_apply, vadd_vsub]

-- Two distinct points determine their affine line; use the stock span equality.
private theorem line_le_of_two_mem {p q x y : P} {S : AffineSubspace ℝ P}
    (hx : x ∈ line[ℝ, p, q]) (hy : y ∈ line[ℝ, p, q]) (hne : x ≠ y)
    (hxS : x ∈ S) (hyS : y ∈ S) : line[ℝ, p, q] ≤ S := by
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hne]
  exact affineSpan_pair_le_of_mem_of_mem hxS hyS

private theorem faceOpposite_span_eq_line (t : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    affineSpan ℝ (Set.range (t.faceOpposite i).points) = line[ℝ, t.points j, t.points k] := by
  have hc : ({i} : Set (Fin 3))ᶜ = {j, k} := by grind
  simp [Simplex.range_faceOpposite_points, hc]

-- The inverse heights have the same ratio as the opposite side lengths.
private theorem incenter_vsub_at_two (t : Triangle ℝ P) :
    ∃ k : ℝ, k ≠ 0 ∧ t.incenter -ᵥ t.points 2 =
      k • ((dist (t.points 2) (t.points 0))⁻¹ • (t.points 0 -ᵥ t.points 2 : V) +
        (dist (t.points 1) (t.points 2))⁻¹ • (t.points 1 -ᵥ t.points 2 : V)) := by
  let a := dist (t.points 1) (t.points 2)
  let b := dist (t.points 2) (t.points 0)
  let w := t.excenterWeights ∅
  let k := w 0 * b
  have ha : 0 < a := dist_pos.mpr (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hb : 0 < b := dist_pos.mpr (t.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have harea₀ : t.volume = 2⁻¹ * t.height 0 * a :=
    t.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have harea₁ : t.volume = 2⁻¹ * t.height 1 * b :=
    t.volume_eq_height_mul (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide)
  have hinv : (t.height 0)⁻¹ * b = (t.height 1)⁻¹ * a := by
    rw [inv_mul_eq_div, inv_mul_eq_div,
      div_eq_div_iff (t.height_pos 0).ne' (t.height_pos 1).ne']
    nlinarith only [harea₀, harea₁]
  have hw : w 0 * b = w 1 * a := by
    simp only [w, Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
      Simplex.excenterWeightsUnnorm_empty_apply, mul_assoc, hinv]
  have hk₀ : k * b⁻¹ = w 0 := by
    rw [show k = w 0 * b from rfl, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
  have hk₁ : k * a⁻¹ = w 1 := by
    rw [show k = w 0 * b from rfl, hw, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  refine ⟨k, (mul_pos (t.excenterWeights_empty_pos 0) hb).ne', ?_⟩
  change t.incenter -ᵥ t.points 2 =
    k • (b⁻¹ • (t.points 0 -ᵥ t.points 2 : V) + a⁻¹ • (t.points 1 -ᵥ t.points 2 : V))
  rw [t.incenter_eq_affineCombination,
    ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub (s := Finset.univ) (k := ℝ)
      (w := w) (p₁ := t.points) (p₂ := t.points 2)
      t.excenterExists_empty.sum_excenterWeights_eq_one,
    Fin.sum_univ_three, vsub_self, smul_zero, add_zero, smul_add, smul_smul, smul_smul, hk₀, hk₁]

private theorem mem_diameter_of_inner_zero {p q x : P}
    (h : ⟪p -ᵥ x, q -ᵥ x⟫ = 0) : x ∈ Sphere.ofDiameter p q := by
  let u : V := p -ᵥ x
  let v : V := q -ᵥ x
  change ⟪u, v⟫ = 0 at h
  have h' : ⟪v, u⟫ = 0 := (real_inner_comm _ _).trans h
  have hsquares : ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, h, h']
    ring
  have hnorm := (sq_eq_sq₀ (norm_nonneg (u + v)) (norm_nonneg (u - v))).mp hsquares
  rw [mem_sphere]
  change dist x (midpoint ℝ p q) = dist p q / 2
  calc
    dist x (midpoint ℝ p q) = ‖midpoint ℝ p q -ᵥ x‖ := by
      rw [dist_comm, dist_eq_norm_vsub V]
    _ = (1 / 2 : ℝ) * ‖u + v‖ := by
      rw [midpoint_vsub_reference, ← smul_add]
      change ‖(1 / 2 : ℝ) • (u + v)‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    _ = dist p q / 2 := by
      rw [hnorm, show u - v = p -ᵥ q from vsub_sub_vsub_cancel_right p q x,
        ← dist_eq_norm_vsub V]
      ring

private theorem touchpoint_mem_diameter (t : Triangle ℝ P) {i j : Fin 3} (hji : j ≠ i) :
    t.touchpoint ∅ i ∈ Sphere.ofDiameter (t.points j) t.incenter := by
  let S := affineSpan ℝ (Set.range (t.faceOpposite i).points)
  have hj : t.points j ∈ S := by
    dsimp only [S]
    rw [Simplex.range_faceOpposite_points]
    exact mem_affineSpan ℝ (Set.mem_image_of_mem _ (by simpa using hji))
  have hn : t.incenter -ᵥ t.touchpoint ∅ i ∈ S.directionᗮ := by
    exact vsub_orthogonalProjection_mem_direction_orthogonal
      (affineSpan ℝ (Set.range (t.faceOpposite i).points)) t.incenter
  exact mem_diameter_of_inner_zero (Submodule.inner_right_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction hj (t.touchpoint_mem_affineSpan ∅ i)) hn)

/-- **The foot from a vertex to the bisector at another lies on the touch chord at the third.**
In a real Euclidean affine space of any dimension, finite or infinite (an affine space over a real
inner product space), let `ABC` be a nondegenerate triangle with incenter `I` and incircle
touchpoints `D`, `E`, `F` on `BC`, `CA`, `AB`. Then `C ≠ I`, `E ≠ F`
and `B ≠ I`, and the whole lines `CI` and `EF` meet in exactly one point `T`. It is the
orthogonal projection of `B` onto `CI`, it differs from `B` and from `C`, and the angle `BTC` is
a right angle. The points `T`, `I`, `D`, `B`, `F` lie on the sphere with diameter `BI`, and `T`
lies on the line through the midpoints of `AB` and `BC`. The theorem does not assert that `T`
lies on the segment `EF`. See Zhao, *Lemmas in Euclidean Geometry*, Lemma 8 (PDF p. 8). Zhao
states the lemma for a triangle in the plane; the statement in an affine space over an arbitrary
real inner product space, where the triangle spans a plane, is derived here. -/
public theorem touchChord_projection (t : Triangle ℝ P) :
    let A := t.points 0
    let B := t.points 1
    let C := t.points 2
    let I := t.incenter
    let D := t.touchpoint ∅ 0
    let E := t.touchpoint ∅ 1
    let F := t.touchpoint ∅ 2
    let L := line[ℝ, C, I]
    let R := line[ℝ, E, F]
    letI : Nonempty L := ⟨⟨C, left_mem_affineSpan_pair ℝ C I⟩⟩
    ∃ T : P, T ∈ L ∧ T ∈ R ∧ (∀ X : P, X ∈ L → X ∈ R → X = T) ∧
      T = (orthogonalProjection L B : P) ∧ T ≠ B ∧ T ≠ C ∧ C ≠ I ∧ E ≠ F ∧ B ≠ I ∧
      ∠ B T C = Real.pi / 2 ∧ ({T, I, D, B, F} : Set P) ⊆ (Sphere.ofDiameter B I : Set P) ∧
      T ∈ line[ℝ, midpoint ℝ A B, midpoint ℝ B C] := by
  intro A B C I D E F L R
  let : Nonempty L := ⟨⟨C, left_mem_affineSpan_pair ℝ C I⟩⟩
  let a := dist B C
  let b := dist C A
  let c := dist A B
  let l := (a + b + c) / 2 - a
  have ha : 0 < a := dist_pos.mpr (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hb : 0 < b := dist_pos.mpr (t.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have hc : 0 < c := dist_pos.mpr (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  let u : V := b⁻¹ • (A -ᵥ C)
  let v : V := a⁻¹ • (B -ᵥ C)
  let T : P := (a / 2) • (u + v) +ᵥ C
  obtain ⟨k, hk, hI⟩ : ∃ k : ℝ, k ≠ 0 ∧ I -ᵥ C = k • (u + v) := incenter_vsub_at_two t
  have hTL : T ∈ L := by
    change (a / 2) • (u + v) +ᵥ C ∈ line[ℝ, C, I]
    apply vadd_left_mem_affineSpan_pair.mpr
    exact ⟨(a / 2) / k, by rw [hI, smul_smul, div_mul_cancel₀ _ hk]⟩
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hb.le),
      ← dist_eq_norm_vsub V, dist_comm A C, inv_mul_cancel₀ hb.ne']
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le),
      ← dist_eq_norm_vsub V, inv_mul_cancel₀ ha.ne']
  have hav : a • v = B -ᵥ C := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hBT : B -ᵥ T = (a / 2) • (v - u) := by
    dsimp only [T]
    rw [vsub_vadd_eq_vsub_sub, ← hav]
    module
  have huv : ⟪u + v, v - u⟫ = 0 := by
    simp only [inner_sub_right, inner_add_left, real_inner_self_eq_norm_sq, hu, hv,
      real_inner_comm v u]
    ring
  have hperp : B -ᵥ T ∈ L.directionᗮ := by
    change B -ᵥ T ∈ (line[ℝ, C, I]).directionᗮ
    rw [direction_affineSpan, Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨r, rfl⟩ := mem_vectorSpan_pair_rev.mp hz
    rw [hI, hBT, smul_smul, real_inner_smul_left, real_inner_smul_right, huv]
    ring
  have hproj : T = (orthogonalProjection L B : P) :=
    (coe_orthogonalProjection_eq_iff_mem (s := L).mpr ⟨hTL, hperp⟩).symm
  -- At `A` both touchpoints have ray distance `l`; the line permits signed coefficients.
  have hEbtw : Sbtw ℝ A E C :=
    t.sbtw_touchpoint_empty (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have hFbtw : Sbtw ℝ A F B :=
    t.sbtw_touchpoint_empty (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide)
  have hlen (j : Fin 3) (hj : 0 ≠ j) : dist A (t.touchpoint ∅ j) = l := by
    have h := t.dist_touchpoint_eq_semiperimeter_sub 0 j hj
    rw [Fin.sum_univ_three] at h
    exact h
  have hlenE : dist A E = l := hlen 1 (by decide)
  have hlenF : dist A F = l := hlen 2 (by decide)
  have hl : 0 < l := hlenE ▸ dist_pos.mpr hEbtw.left_ne
  have hE : E -ᵥ A = (l / b) • (C -ᵥ A : V) := by
    simpa only [hlenE, dist_comm A C] using vsub_eq_dist_ratio_smul_of_sbtw hEbtw
  have hF : F -ᵥ A = (l / c) • (B -ᵥ A : V) := by
    simpa only [hlenF] using vsub_eq_dist_ratio_smul_of_sbtw hFbtw
  have hTA : T -ᵥ A = (1 / 2 : ℝ) • (B -ᵥ A : V) + ((1 - a / b) / 2) • (C -ᵥ A : V) := by
    have hAC : (A -ᵥ C : V) = -(C -ᵥ A) := (neg_vsub_eq_vsub_rev C A).symm
    have hBC : (B -ᵥ C : V) = (B -ᵥ A) - (C -ᵥ A) :=
      (vsub_sub_vsub_cancel_right B C A).symm
    have hcancel : (a / 2) * a⁻¹ = (1 / 2 : ℝ) := by
      field_simp [ha.ne']
    simp only [T, u, v, vadd_vsub_assoc, hAC, hBC, smul_add, smul_sub, smul_neg, smul_smul,
      hcancel]
    module
  have hTR : T ∈ R := by
    let r := c / (2 * l)
    have h₁ : r * (l / c) = 1 / 2 := by
      dsimp only [r]
      field_simp [hc.ne', hl.ne']
    have h₂ : (1 - r) * (l / b) = (1 - a / b) / 2 := by
      calc
        (1 - r) * (l / b) = (l - c / 2) / b := by
          dsimp only [r]
          field_simp [hl.ne', hb.ne']
        _ = (1 - a / b) / 2 := by
          dsimp only [l]
          field_simp [hb.ne']
          ring
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨r, vsub_left_cancel (show (AffineMap.lineMap E F r -ᵥ A : V) = T -ᵥ A from ?_)⟩
    rw [lineMap_vsub_reference, hE, hF, smul_smul, smul_smul, h₁, h₂, hTA, add_comm]
  have hBoff : B ∉ R := by
    intro hBR
    have hsub : R ≤ line[ℝ, A, B] := line_le_of_two_mem (right_mem_affineSpan_pair ℝ E F) hBR
      hFbtw.ne_right hFbtw.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ A B)
    have hh := hsub (left_mem_affineSpan_pair ℝ E F)
    rw [← faceOpposite_span_eq_line t (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide)] at hh
    exact t.touchpoint_empty_notMem_affineSpan_of_ne (i := 1) (j := 2) (by decide) hh
  have hCoff : C ∉ R := by
    intro hCR
    have hsub : R ≤ line[ℝ, A, C] := line_le_of_two_mem (left_mem_affineSpan_pair ℝ E F) hCR
      hEbtw.ne_right hEbtw.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ A C)
    have hh := hsub (right_mem_affineSpan_pair ℝ E F)
    rw [← faceOpposite_span_eq_line t (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide)] at hh
    exact t.touchpoint_empty_notMem_affineSpan_of_ne (i := 2) (j := 1) (by decide) hh
  have hCL : C ∈ L := left_mem_affineSpan_pair ℝ C I
  have hIL : I ∈ L := right_mem_affineSpan_pair ℝ C I
  have huniq (X : P) (hXL : X ∈ L) (hXR : X ∈ R) : X = T := by
    by_contra hne
    exact hCoff (line_le_of_two_mem hXL hTL hne hXR hTR hCL)
  have hangle : ∠ B T C = Real.pi / 2 := by
    rw [hproj]
    exact angle_self_orthogonalProjection B hCL
  have hTsphere : T ∈ Sphere.ofDiameter B I :=
    mem_diameter_of_inner_zero (Submodule.inner_left_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction hIL hTL) hperp)
  -- The same signed parameter on `AB`'s and `BC`'s midpoints is the image of a point on `AC`
  -- under the midpoint map with center `B`.
  have hmid : T ∈ line[ℝ, midpoint ℝ A B, midpoint ℝ B C] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨1 - a / b, vsub_left_cancel (show
      (AffineMap.lineMap (midpoint ℝ A B) (midpoint ℝ B C) (1 - a / b) -ᵥ A : V) =
        T -ᵥ A from ?_)⟩
    rw [lineMap_vsub_reference, midpoint_vsub_reference, midpoint_vsub_reference, vsub_self, hTA]
    module
  refine ⟨T, hTL, hTR, huniq, hproj, fun h ↦ hBoff (h ▸ hTR), fun h ↦ hCoff (h ▸ hTR),
    (t.incenter_ne_point 2).symm, t.touchpoint_empty_injective.ne (by decide : (1 : Fin 3) ≠ 2),
    (t.incenter_ne_point 1).symm, hangle, ?_, hmid⟩
  intro X hX
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl
  · exact hTsphere
  · exact (Sphere.isDiameter_ofDiameter B I).right_mem
  · exact touchpoint_mem_diameter t (i := 0) (j := 1) (by decide)
  · exact (Sphere.isDiameter_ofDiameter B I).left_mem
  · exact touchpoint_mem_diameter t (i := 2) (j := 1) (by decide)

end Affine.Triangle
