/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Isometry
public import MathlibExt.Geometry.LebesgueUniversalCoveringJung
public import MathlibExt.Geometry.LebesgueUniversalCoveringHansen
public import MathlibExt.Geometry.LebesgueUniversalCoveringSprague
public import MathlibExt.Geometry.LebesgueUniversalCoveringWidth
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantPal1920HexagonUpperBoundHolds
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantPal1920TruncatedHexagonUpperBoundHolds
public import MathlibExt.Geometry.LebesgueUniversalCoveringConstantElekes1994MinimalCoverExistsHolds
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea

/-!
# Elekes's disk-and-triangle lower bound

This module defines the statement `elekes1994DiskTriangleLowerBound`, that the Lebesgue universal
covering constant is at least $0.8257$, and proves it as
`elekes1994DiskTriangleLowerBound_holds`.

## Proof

A universal convex cover $\Omega$ contains a closed disk $D$ of radius $1/2$, which after a
translation is centred at the origin, and the three vertices $P_1, P_2, P_3$ of an equilateral
triangle of side $1$. For a unit vector $u$ let $C(u)$ be the closed cone of half-angle $\pi/6$
around $u$. Two such cones whose axes make an angle of at least $\pi/3$ intersect in a subset of a
line, a null set. The six sectors $D \cap C(u)$ with axes $\pi/3$ apart thus fit almost disjointly
into $D$, and all the sectors $D \cap C(u)$ have the same area since a reflection maps one onto
another, so each has area at most $\pi/24$.

For a point $P = d u$ of $\Omega$ with $d \ge 0$ and $\lVert u \rVert = 1$, the two triangles with
vertices $0$, $P$ and a point of the circle at angle $\pm \pi/6$ from $u$ lie in
$\Omega \cap C(u)$ and have total area $d/4$. Removing the sector $D \cap C(u)$ from $D$ and adding
these triangles gives area at least $\pi/4 - \pi/24 + d/4$ inside $\Omega$.

If some vertex has norm at least $1$, this already exceeds $0.8257$. Otherwise the law of
cosines shows that the directions of any two vertices make an angle of at least $\pi/3$, so
the three wedges and $D$ minus the three sectors are almost disjoint, and the area of $\Omega$
is at least $\pi/4 - \pi/8 + (\lVert P_1 \rVert + \lVert P_2 \rVert + \lVert P_3 \rVert)/4$.
The sum of the distances from any point to the vertices of an equilateral triangle of side $1$
is at least $\sqrt{3}$, so the area is at least $\pi/8 + \sqrt{3}/4 > 0.8257$; this is the area
of the convex hull of the disk and the triangle when the two share their centre.

## References

* György Elekes, Generalized breadths, circular Cantor sets, and the least area UCC, Discrete
  Comput. Geom. 12 (1994), 439–449, DOI 10.1007/BF02574391.
-/

open MeasureTheory Metric Set Module

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

section Helpers

/-- The inner product of two points of the plane in coordinates. -/
private theorem inner_coord (x y : Plane) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- The squared norm of a point of the plane in coordinates. -/
private theorem norm_sq_coord (x : Plane) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]
  ring

/-- The first coordinate of a point given by its coordinates. -/
private theorem vec_zero (a b : ℝ) : (WithLp.toLp 2 ![a, b] : Plane).ofLp 0 = a := by
  simp

/-- The second coordinate of a point given by its coordinates. -/
private theorem vec_one (a b : ℝ) : (WithLp.toLp 2 ![a, b] : Plane).ofLp 1 = b := by
  simp

/-- The closed cone of half-angle `π/6` around a unit vector `u`. -/
private noncomputable def cone (u : Plane) : Set Plane :=
  {y | Real.sqrt 3 / 2 * ‖y‖ ≤ inner ℝ u y}

private theorem convex_cone (u : Plane) : Convex ℝ (cone u) := by
  intro y hy z hz a b ha hb hab
  simp only [cone, mem_ofPred_eq] at hy hz ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : ‖a • y + b • z‖ ≤ a * ‖y‖ + b * ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h3 : 0 ≤ Real.sqrt 3 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left hy ha,
    mul_le_mul_of_nonneg_left hz hb]

private theorem isClosed_cone (u : Plane) : IsClosed (cone u) :=
  isClosed_le (by fun_prop) (by fun_prop)

/-- A line through the origin of the plane is a null set. -/
private theorem volume_span_singleton (v : Plane) :
    volume (Submodule.span ℝ {v} : Set Plane) = 0 := by
  apply Measure.addHaar_submodule
  intro h
  have h1 := finrank_span_le_card (R := ℝ) ({v} : Set Plane)
  rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
  simp at h1

/-- Two cones whose unit axes make an angle of at least `π/3` meet inside a line. -/
private theorem cone_inter_subset {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v ≤ 1 / 2) : cone u ∩ cone v ⊆ Submodule.span ℝ {u + v} := by
  rintro y ⟨hyu, hyv⟩
  simp only [cone, mem_ofPred_eq] at hyu hyv
  have hs : ‖u + v‖ ^ 2 ≤ Real.sqrt 3 ^ 2 := by
    rw [norm_add_sq_real, hu, hv, Real.sq_sqrt (by norm_num)]
    linarith
  have hs' : ‖u + v‖ ≤ Real.sqrt 3 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg 3) two_ne_zero).1 hs
  have hcs : inner ℝ (u + v) y ≤ ‖u + v‖ * ‖y‖ := real_inner_le_norm _ _
  have hsum : Real.sqrt 3 * ‖y‖ ≤ inner ℝ (u + v) y := by
    rw [inner_add_left]
    linarith
  have hle : ‖u + v‖ * ‖y‖ ≤ Real.sqrt 3 * ‖y‖ := mul_le_mul_of_nonneg_right hs' (norm_nonneg _)
  have heq : inner ℝ (u + v) y = ‖u + v‖ * ‖y‖ := le_antisymm hcs (by linarith)
  rw [inner_eq_norm_mul_iff_real] at heq
  rcases eq_or_ne ‖u + v‖ 0 with h0 | h0
  · have h3 : 0 < Real.sqrt 3 := by positivity
    have hy : ‖y‖ = 0 := by
      rw [h0, zero_mul] at hle
      nlinarith [norm_nonneg y]
    rw [norm_eq_zero.1 hy]
    exact Submodule.zero_mem _
  · refine Submodule.mem_span_singleton.2 ⟨‖u + v‖⁻¹ * ‖y‖, ?_⟩
    rw [mul_smul, heq, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- Two cones whose unit axes make an angle of at least `π/3` meet in a null set. -/
private theorem volume_cone_inter {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v ≤ 1 / 2) : volume (cone u ∩ cone v) = 0 :=
  measure_mono_null (cone_inter_subset hu hv huv) (volume_span_singleton _)

/-- A line `{y | ⟪w, y⟫ = 0}` with `w ≠ 0` is a null set. -/
private theorem volume_hyperplane {w : Plane} (hw : w ≠ 0) :
    volume {y : Plane | inner ℝ w y = 0} = 0 := by
  have h := Measure.addHaar_submodule volume (LinearMap.ker (innerₛₗ ℝ w)) (by
    intro htop
    have hmem : w ∈ LinearMap.ker (innerₛₗ ℝ w) := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq] at hmem
    exact hw (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hmem)))
  refine measure_mono_null (fun y hy => ?_) h
  rw [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
  exact hy

/-- The closed disk of radius `1/2` about the origin. -/
private noncomputable abbrev disk : Set Plane := closedBall 0 (1 / 2)

private theorem volume_disk : volume disk = ENNReal.ofReal (Real.pi / 4) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem measurableSet_disk_inter_cone (u : Plane) : MeasurableSet (disk ∩ cone u) :=
  measurableSet_closedBall.inter (isClosed_cone u).measurableSet

/-- All sectors `disk ∩ cone u` with `u` a unit vector have the same area: a reflection maps
one onto another. -/
private theorem volume_disk_inter_cone_eq {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    volume (disk ∩ cone u) = volume (disk ∩ cone v) := by
  set R := Submodule.reflection (ℝ ∙ (u - v))ᗮ
  have hRu : R u = v := Submodule.reflection_sub (hu.trans hv.symm)
  have hpre : disk ∩ cone u = R ⁻¹' (disk ∩ cone v) := by
    ext x
    simp only [mem_inter_iff, mem_closedBall, dist_zero_right, cone, mem_ofPred_eq, mem_preimage,
      LinearIsometryEquiv.norm_map]
    rw [← hRu, LinearIsometryEquiv.inner_map_map]
  rw [hpre, R.measurePreserving.measure_preimage
    (measurableSet_disk_inter_cone v).nullMeasurableSet]

/-- First coordinates of six unit vectors `π/3` apart. -/
private noncomputable def hexX : Fin 6 → ℝ := ![1, 1 / 2, -1 / 2, -1, -1 / 2, 1 / 2]

/-- Second coordinates of six unit vectors `π/3` apart. -/
private noncomputable def hexY : Fin 6 → ℝ :=
  ![0, Real.sqrt 3 / 2, Real.sqrt 3 / 2, 0, -(Real.sqrt 3 / 2), -(Real.sqrt 3 / 2)]

/-- Six unit vectors `π/3` apart. -/
private noncomputable def hexDir (k : Fin 6) : Plane := WithLp.toLp 2 ![hexX k, hexY k]

private theorem hexDir_norm (k : Fin 6) : ‖hexDir k‖ = 1 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h : ‖hexDir k‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_coord, hexDir, vec_zero, vec_one]
    fin_cases k <;> simp [hexX, hexY] <;> nlinarith [h3]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h

private theorem hexDir_inner {k l : Fin 6} (hkl : k ≠ l) :
    inner ℝ (hexDir k) (hexDir l) ≤ 1 / 2 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [inner_coord, hexDir, hexDir, vec_zero, vec_zero, vec_one, vec_one]
  fin_cases k <;> fin_cases l <;> simp [hexX, hexY] at hkl ⊢ <;> nlinarith [h3]

/-- A sector of half-angle `π/6` of the disk of radius `1/2` has area at most `π/24`. -/
private theorem volume_disk_inter_cone_le {u : Plane} (hu : ‖u‖ = 1) :
    volume (disk ∩ cone u) ≤ ENNReal.ofReal (Real.pi / 24) := by
  set S : Fin 6 → Set Plane := fun k => disk ∩ cone (hexDir k)
  have hU : volume (⋃ k, S k) = ∑ k, volume (S k) := by
    rw [measure_iUnion₀ ?_ ?_, tsum_fintype]
    · intro k l hkl
      exact measure_mono_null (inter_subset_inter inter_subset_right inter_subset_right)
        (volume_cone_inter (hexDir_norm k) (hexDir_norm l) (hexDir_inner hkl))
    · exact fun k => (measurableSet_disk_inter_cone _).nullMeasurableSet
  have hle : volume (⋃ k, S k) ≤ volume disk :=
    measure_mono (iUnion_subset fun _ => inter_subset_left)
  rw [hU, Finset.sum_congr rfl (fun k _ => volume_disk_inter_cone_eq (hexDir_norm k) hu),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, volume_disk] at hle
  have h6 : ENNReal.ofReal (Real.pi / 4) = 6 * ENNReal.ofReal (Real.pi / 24) := by
    rw [show (6 : ENNReal) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [h6] at hle
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 hle

/-- The vector obtained by rotating `u` by a right angle. -/
private noncomputable def perp (u : Plane) : Plane := WithLp.toLp 2 ![-u.ofLp 1, u.ofLp 0]

/-- The point of norm `1/2` at angle `π/6` from a unit vector `u`, counterclockwise. -/
private noncomputable def qPlus (u : Plane) : Plane :=
  WithLp.toLp 2 ![Real.sqrt 3 / 4 * u.ofLp 0 - 1 / 4 * u.ofLp 1,
    Real.sqrt 3 / 4 * u.ofLp 1 + 1 / 4 * u.ofLp 0]

/-- The point of norm `1/2` at angle `π/6` from a unit vector `u`, clockwise. -/
private noncomputable def qMinus (u : Plane) : Plane :=
  WithLp.toLp 2 ![Real.sqrt 3 / 4 * u.ofLp 0 + 1 / 4 * u.ofLp 1,
    Real.sqrt 3 / 4 * u.ofLp 1 - 1 / 4 * u.ofLp 0]

private theorem convex_inner_nonneg (w : Plane) : Convex ℝ {y : Plane | 0 ≤ inner ℝ w y} := by
  intro y hy z hz a b ha hb _
  simp only [mem_ofPred_eq] at hy hz ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  positivity

private theorem convex_inner_nonpos (w : Plane) : Convex ℝ {y : Plane | inner ℝ w y ≤ 0} := by
  intro y hy z hz a b ha hb _
  simp only [mem_ofPred_eq] at hy hz ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_nonneg ha (neg_nonneg.2 hy), mul_nonneg hb (neg_nonneg.2 hz)]

private theorem isCompact_triangle (a b c : Plane) :
    IsCompact (convexHull ℝ ({a, b, c} : Set Plane)) :=
  (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

/-- **The wedge at a point.** If a convex set contains the disk of radius `1/2` about the
origin and the point `d • u`, with `u` a unit vector and `d ≥ 0`, then it contains a set of area
`d/4` inside the cone around `u`. -/
private theorem exists_wedge {Ω : Set Plane} (hΩ : Convex ℝ Ω) (hD : disk ⊆ Ω) {u : Plane}
    (hu : ‖u‖ = 1) {d : ℝ} (hd : 0 ≤ d) (hP : d • u ∈ Ω) :
    ∃ W ⊆ Ω, W ⊆ cone u ∧ NullMeasurableSet W volume ∧
      volume W = ENNReal.ofReal (d / 4) := by
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    rw [← norm_sq_coord, hu, one_pow]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hP0 : (d • u).ofLp 0 = d * u.ofLp 0 := by simp
  have hP1 : (d • u).ofLp 1 = d * u.ofLp 1 := by simp
  -- Norms and inner products of the vertices.
  have hQp : ‖qPlus u‖ = 1 / 2 := by
    refine (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [norm_sq_coord, qPlus, vec_zero, vec_one]
    linear_combination ((Real.sqrt 3 ^ 2 + 1) / 16) * hu2 + (1 / 16) * hs
  have hQm : ‖qMinus u‖ = 1 / 2 := by
    refine (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [norm_sq_coord, qMinus, vec_zero, vec_one]
    linear_combination ((Real.sqrt 3 ^ 2 + 1) / 16) * hu2 + (1 / 16) * hs
  have hPn : ‖d • u‖ = d := by rw [norm_smul, hu, Real.norm_of_nonneg hd, mul_one]
  have huQp : inner ℝ u (qPlus u) = Real.sqrt 3 / 4 := by
    rw [inner_coord, qPlus, vec_zero, vec_one]
    linear_combination (Real.sqrt 3 / 4) * hu2
  have huQm : inner ℝ u (qMinus u) = Real.sqrt 3 / 4 := by
    rw [inner_coord, qMinus, vec_zero, vec_one]
    linear_combination (Real.sqrt 3 / 4) * hu2
  have huP : inner ℝ u (d • u) = d := by
    rw [inner_coord, hP0, hP1]
    linear_combination d * hu2
  have hwQp : inner ℝ (perp u) (qPlus u) = 1 / 4 := by
    rw [inner_coord, perp, qPlus, vec_zero, vec_one, vec_zero, vec_one]
    linear_combination (1 / 4) * hu2
  have hwQm : inner ℝ (perp u) (qMinus u) = -(1 / 4) := by
    rw [inner_coord, perp, qMinus, vec_zero, vec_one, vec_zero, vec_one]
    linear_combination (-(1 / 4)) * hu2
  have hwP : inner ℝ (perp u) (d • u) = 0 := by
    rw [inner_coord, perp, hP0, hP1, vec_zero, vec_one]
    ring
  have hw0 : perp u ≠ 0 := by
    have h' : ‖perp u‖ ^ 2 = 1 := by
      rw [norm_sq_coord, perp, vec_zero, vec_one]
      linear_combination hu2
    intro h
    rw [h, norm_zero] at h'
    norm_num at h'
  -- Membership of the vertices.
  have h0D : (0 : Plane) ∈ Ω := hD (mem_closedBall_self (by norm_num))
  have hQpΩ : qPlus u ∈ Ω := hD (by rw [mem_closedBall, dist_zero_right, hQp])
  have hQmΩ : qMinus u ∈ Ω := hD (by rw [mem_closedBall, dist_zero_right, hQm])
  have h0C : (0 : Plane) ∈ cone u := by simp [cone]
  have hQpC : qPlus u ∈ cone u := by
    simp only [cone, mem_ofPred_eq, hQp, huQp]
    linarith
  have hQmC : qMinus u ∈ cone u := by
    simp only [cone, mem_ofPred_eq, hQm, huQm]
    linarith
  have hPC : d • u ∈ cone u := by
    simp only [cone, mem_ofPred_eq, hPn, huP]
    nlinarith
  set Tp := convexHull ℝ ({0, qPlus u, d • u} : Set Plane) with hTp
  set Tm := convexHull ℝ ({0, qMinus u, d • u} : Set Plane) with hTm
  have hTpΩ : Tp ⊆ Ω :=
    convexHull_min (insert_subset_iff.2 ⟨h0D, insert_subset_iff.2 ⟨hQpΩ,
      singleton_subset_iff.2 hP⟩⟩) hΩ
  have hTmΩ : Tm ⊆ Ω :=
    convexHull_min (insert_subset_iff.2 ⟨h0D, insert_subset_iff.2 ⟨hQmΩ,
      singleton_subset_iff.2 hP⟩⟩) hΩ
  have hTpC : Tp ⊆ cone u :=
    convexHull_min (insert_subset_iff.2 ⟨h0C, insert_subset_iff.2 ⟨hQpC,
      singleton_subset_iff.2 hPC⟩⟩) (convex_cone u)
  have hTmC : Tm ⊆ cone u :=
    convexHull_min (insert_subset_iff.2 ⟨h0C, insert_subset_iff.2 ⟨hQmC,
      singleton_subset_iff.2 hPC⟩⟩) (convex_cone u)
  have hTpH : Tp ⊆ {y : Plane | 0 ≤ inner ℝ (perp u) y} :=
    convexHull_min (insert_subset_iff.2 ⟨by simp, insert_subset_iff.2 ⟨by
      simp only [mem_ofPred_eq, hwQp]; norm_num, singleton_subset_iff.2 (by
      simp only [mem_ofPred_eq, hwP]; norm_num)⟩⟩) (convex_inner_nonneg _)
  have hTmH : Tm ⊆ {y : Plane | inner ℝ (perp u) y ≤ 0} :=
    convexHull_min (insert_subset_iff.2 ⟨by simp, insert_subset_iff.2 ⟨by
      simp only [mem_ofPred_eq, hwQm]; norm_num, singleton_subset_iff.2 (by
      simp only [mem_ofPred_eq, hwP]; norm_num)⟩⟩) (convex_inner_nonpos _)
  have hvTp : volume Tp = ENNReal.ofReal (d / 8) := by
    rw [← ENNReal.ofReal_toReal (isCompact_triangle _ _ _).measure_lt_top.ne,
      MeasureTheory.toReal_volume_convexHull_triangle, sub_zero, sub_zero, hP0, hP1, qPlus,
      vec_zero, vec_one]
    congr 1
    rw [show (Real.sqrt 3 / 4 * u.ofLp 0 - 1 / 4 * u.ofLp 1) * (d * u.ofLp 1) -
        (Real.sqrt 3 / 4 * u.ofLp 1 + 1 / 4 * u.ofLp 0) * (d * u.ofLp 0) = -(d / 4) by
      linear_combination (-(d / 4)) * hu2, abs_neg, abs_of_nonneg (by positivity)]
    ring
  have hvTm : volume Tm = ENNReal.ofReal (d / 8) := by
    rw [← ENNReal.ofReal_toReal (isCompact_triangle _ _ _).measure_lt_top.ne,
      MeasureTheory.toReal_volume_convexHull_triangle, sub_zero, sub_zero, hP0, hP1, qMinus,
      vec_zero, vec_one]
    congr 1
    rw [show (Real.sqrt 3 / 4 * u.ofLp 0 + 1 / 4 * u.ofLp 1) * (d * u.ofLp 1) -
        (Real.sqrt 3 / 4 * u.ofLp 1 - 1 / 4 * u.ofLp 0) * (d * u.ofLp 0) = d / 4 by
      linear_combination (d / 4) * hu2, abs_of_nonneg (by positivity)]
    ring
  have hmTm : NullMeasurableSet Tm volume :=
    (isCompact_triangle _ _ _).isClosed.measurableSet.nullMeasurableSet
  have hmTp : NullMeasurableSet Tp volume :=
    (isCompact_triangle _ _ _).isClosed.measurableSet.nullMeasurableSet
  have hdisj : AEDisjoint volume Tp Tm := by
    refine measure_mono_null (fun y hy => ?_) (volume_hyperplane hw0)
    exact le_antisymm (hTmH hy.2) (hTpH hy.1)
  refine ⟨Tp ∪ Tm, union_subset hTpΩ hTmΩ, union_subset hTpC hTmC, hmTp.union hmTm, ?_⟩
  rw [measure_union₀ hmTm hdisj, hvTp, hvTm, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  congr 1
  ring

/-- Every nonzero point is a nonnegative multiple of a unit vector. -/
private theorem exists_unit {P : Plane} (hP : P ≠ 0) : ∃ u : Plane, ‖u‖ = 1 ∧ ‖P‖ • u = P :=
  ⟨‖P‖⁻¹ • P, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hP)],
    by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hP), one_smul]⟩

/-- The final estimate, in `ℝ≥0∞`. -/
private theorem finish_bound {V e : ENNReal} {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (h1 : ENNReal.ofReal (Real.pi / 4) ≤ e + ENNReal.ofReal t)
    (h2 : e + ENNReal.ofReal x ≤ V) (h3 : 0.8257 + t ≤ Real.pi / 4 + x) :
    ENNReal.ofReal 0.8257 ≤ V := by
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal t) ENNReal.ofReal_ne_top ?_
  calc ENNReal.ofReal 0.8257 + ENNReal.ofReal t = ENNReal.ofReal (0.8257 + t) :=
        (ENNReal.ofReal_add (by norm_num) ht).symm
    _ ≤ ENNReal.ofReal (Real.pi / 4 + x) := ENNReal.ofReal_le_ofReal h3
    _ = ENNReal.ofReal (Real.pi / 4) + ENNReal.ofReal x :=
        ENNReal.ofReal_add (by positivity) hx
    _ ≤ e + ENNReal.ofReal t + ENNReal.ofReal x := by gcongr
    _ = e + ENNReal.ofReal x + ENNReal.ofReal t := add_right_comm _ _ _
    _ ≤ V + ENNReal.ofReal t := by gcongr

/-- **One far vertex.** A convex set containing the disk of radius `1/2` about the origin and a
point of norm at least `1` has area at least `0.8257`. -/
private theorem bound_of_far {Ω : Set Plane} (hΩ : Convex ℝ Ω) (hD : disk ⊆ Ω) {P : Plane}
    (hP : P ∈ Ω) (h1 : 1 ≤ ‖P‖) : ENNReal.ofReal 0.8257 ≤ volume Ω := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h1
    norm_num at h1
  obtain ⟨u, hu, hPu⟩ := exists_unit hP0
  obtain ⟨W, hWΩ, hWC, hWm, hWv⟩ := exists_wedge hΩ hD hu (norm_nonneg P) (hPu.symm ▸ hP)
  refine finish_bound (e := volume (disk \ cone u)) (t := Real.pi / 24) (x := ‖P‖ / 4)
    (by positivity) (by positivity) ?_ ?_ ?_
  · rw [← volume_disk]
    calc volume disk ≤ volume ((disk \ cone u) ∪ (disk ∩ cone u)) :=
          measure_mono (by rw [sdiff_union_inter])
      _ ≤ volume (disk \ cone u) + volume (disk ∩ cone u) := measure_union_le _ _
      _ ≤ _ := by gcongr; exact volume_disk_inter_cone_le hu
  · have hdis : Disjoint (disk \ cone u) W := disjoint_left.2 fun _ hx hxW => hx.2 (hWC hxW)
    rw [← hWv, ← measure_union₀ hWm hdis.aedisjoint]
    exact measure_mono (union_subset (sdiff_subset.trans hD) hWΩ)
  · nlinarith [Real.pi_gt_three]

/-- If two points of norm less than `1` are at distance `1`, their directions make an angle of
at least `π/3`. -/
private theorem inner_le_half {u v : Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a < 1)
    (hb1 : b < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ‖a • u - b • v‖ = 1) :
    inner ℝ u v ≤ 1 / 2 := by
  by_contra hlt
  push Not at hlt
  have h2 : ‖a • u - b • v‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b * inner ℝ u v) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hu,
      hv, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    ring
  rw [h, one_pow] at h2
  have key : a ^ 2 + b ^ 2 - a * b < 1 := by
    rcases le_total a b with hab | hab
    · nlinarith [mul_nonneg ha (sub_nonneg.2 hab),
        mul_pos (sub_pos.2 hb1) (show 0 < 1 + b by linarith)]
    · nlinarith [mul_nonneg hb (sub_nonneg.2 hab),
        mul_pos (sub_pos.2 ha1) (show 0 < 1 + a by linarith)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (show 0 ≤ 2 * inner ℝ u v - 1 by linarith)]

/-- The sum of the distances from the origin to the vertices of an equilateral triangle of
side `1` is at least `√3`. -/
private theorem sqrt_three_le_sum_norm {P₁ P₂ P₃ : Plane} (h₁₂ : ‖P₁ - P₂‖ = 1)
    (h₁₃ : ‖P₁ - P₃‖ = 1) (h₂₃ : ‖P₂ - P₃‖ = 1) : Real.sqrt 3 ≤ ‖P₁‖ + ‖P₂‖ + ‖P₃‖ := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hnorm : ∀ x y z : Plane, ‖x - y‖ = 1 → ‖x - z‖ = 1 → ‖y - z‖ = 1 →
      ‖(x - y) + (x - z)‖ = Real.sqrt 3 := by
    intro x y z hxy hxz hyz
    have h1 := norm_sub_sq_real (x - y) (x - z)
    rw [show x - y - (x - z) = -(y - z) by abel, norm_neg, hyz, hxy, hxz] at h1
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, hxy, hxz]
    congr 1
    linarith
  have n1 := hnorm P₁ P₂ P₃ h₁₂ h₁₃ h₂₃
  have n2 := hnorm P₂ P₁ P₃ (by rw [norm_sub_rev]; exact h₁₂) h₂₃ h₁₃
  have n3 := hnorm P₃ P₁ P₂ (by rw [norm_sub_rev]; exact h₁₃) (by rw [norm_sub_rev]; exact h₂₃)
    h₁₂
  have c1 := real_inner_le_norm P₁ ((P₁ - P₂) + (P₁ - P₃))
  have c2 := real_inner_le_norm P₂ ((P₂ - P₁) + (P₂ - P₃))
  have c3 := real_inner_le_norm P₃ ((P₃ - P₁) + (P₃ - P₂))
  rw [n1] at c1
  rw [n2] at c2
  rw [n3] at c3
  have e : inner ℝ P₁ ((P₁ - P₂) + (P₁ - P₃)) + inner ℝ P₂ ((P₂ - P₁) + (P₂ - P₃)) +
      inner ℝ P₃ ((P₃ - P₁) + (P₃ - P₂)) = ‖P₁ - P₂‖ ^ 2 + ‖P₁ - P₃‖ ^ 2 + ‖P₂ - P₃‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
    simp only [inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm P₁ P₂, real_inner_comm P₁ P₃, real_inner_comm P₂ P₃]
    ring
  rw [h₁₂, h₁₃, h₂₃] at e
  nlinarith [mul_pos hs0 hs0]

/-- **The main estimate.** A convex set containing the disk of radius `1/2` about the origin and
the vertices of an equilateral triangle of side `1` has area at least `0.8257`. -/
private theorem bound_of_disk_triangle {Ω : Set Plane} (hΩ : Convex ℝ Ω) (hD : disk ⊆ Ω)
    {P₁ P₂ P₃ : Plane} (h₁ : P₁ ∈ Ω) (h₂ : P₂ ∈ Ω) (h₃ : P₃ ∈ Ω) (h₁₂ : ‖P₁ - P₂‖ = 1)
    (h₁₃ : ‖P₁ - P₃‖ = 1) (h₂₃ : ‖P₂ - P₃‖ = 1) : ENNReal.ofReal 0.8257 ≤ volume Ω := by
  by_cases hfar : 1 ≤ ‖P₁‖ ∨ 1 ≤ ‖P₂‖ ∨ 1 ≤ ‖P₃‖
  · rcases hfar with h | h | h
    exacts [bound_of_far hΩ hD h₁ h, bound_of_far hΩ hD h₂ h, bound_of_far hΩ hD h₃ h]
  push Not at hfar
  obtain ⟨d₁, d₂, d₃⟩ := hfar
  have hne : ∀ {P Q : Plane}, ‖P - Q‖ = 1 → ‖Q‖ < 1 → P ≠ 0 := by
    rintro P Q hPQ hQ rfl
    rw [zero_sub, norm_neg] at hPQ
    linarith
  obtain ⟨u₁, hu₁, hP₁⟩ := exists_unit (hne h₁₂ d₂)
  obtain ⟨u₂, hu₂, hP₂⟩ := exists_unit (hne (by rw [norm_sub_rev]; exact h₁₂) d₁)
  obtain ⟨u₃, hu₃, hP₃⟩ := exists_unit (hne (by rw [norm_sub_rev]; exact h₁₃) d₁)
  have i₁₂ : inner ℝ u₁ u₂ ≤ 1 / 2 :=
    inner_le_half (norm_nonneg _) (norm_nonneg _) d₁ d₂ hu₁ hu₂ (by rw [hP₁, hP₂]; exact h₁₂)
  have i₁₃ : inner ℝ u₁ u₃ ≤ 1 / 2 :=
    inner_le_half (norm_nonneg _) (norm_nonneg _) d₁ d₃ hu₁ hu₃ (by rw [hP₁, hP₃]; exact h₁₃)
  have i₂₃ : inner ℝ u₂ u₃ ≤ 1 / 2 :=
    inner_le_half (norm_nonneg _) (norm_nonneg _) d₂ d₃ hu₂ hu₃ (by rw [hP₂, hP₃]; exact h₂₃)
  obtain ⟨W₁, hW₁Ω, hW₁C, hW₁m, hW₁v⟩ := exists_wedge hΩ hD hu₁ (norm_nonneg _) (hP₁.symm ▸ h₁)
  obtain ⟨W₂, hW₂Ω, hW₂C, hW₂m, hW₂v⟩ := exists_wedge hΩ hD hu₂ (norm_nonneg _) (hP₂.symm ▸ h₂)
  obtain ⟨W₃, hW₃Ω, hW₃C, hW₃m, hW₃v⟩ := exists_wedge hΩ hD hu₃ (norm_nonneg _) (hP₃.symm ▸ h₃)
  set E := disk \ (cone u₁ ∪ cone u₂ ∪ cone u₃) with hE
  have hE₁ : Disjoint E W₁ := disjoint_left.2 fun _ hx hxW => hx.2 (Or.inl (Or.inl (hW₁C hxW)))
  have hE₂ : Disjoint E W₂ := disjoint_left.2 fun _ hx hxW => hx.2 (Or.inl (Or.inr (hW₂C hxW)))
  have hE₃ : Disjoint E W₃ := disjoint_left.2 fun _ hx hxW => hx.2 (Or.inr (hW₃C hxW))
  have h₁₂' : AEDisjoint volume W₁ W₂ :=
    measure_mono_null (inter_subset_inter hW₁C hW₂C) (volume_cone_inter hu₁ hu₂ i₁₂)
  have h₁₃' : AEDisjoint volume W₁ W₃ :=
    measure_mono_null (inter_subset_inter hW₁C hW₃C) (volume_cone_inter hu₁ hu₃ i₁₃)
  have h₂₃' : AEDisjoint volume W₂ W₃ :=
    measure_mono_null (inter_subset_inter hW₂C hW₃C) (volume_cone_inter hu₂ hu₃ i₂₃)
  have hU : volume (E ∪ W₁ ∪ W₂ ∪ W₃) = volume E + ENNReal.ofReal (‖P₁‖ / 4 + ‖P₂‖ / 4 +
      ‖P₃‖ / 4) := by
    rw [measure_union₀ hW₃m ((hE₃.aedisjoint.union_left h₁₃').union_left h₂₃'),
      measure_union₀ hW₂m (hE₂.aedisjoint.union_left h₁₂'), measure_union₀ hW₁m hE₁.aedisjoint,
      hW₁v, hW₂v, hW₃v, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [add_assoc]
  refine finish_bound (e := volume E) (t := Real.pi / 24 + Real.pi / 24 + Real.pi / 24)
    (x := ‖P₁‖ / 4 + ‖P₂‖ / 4 + ‖P₃‖ / 4) (by positivity) (by positivity) ?_ ?_ ?_
  · rw [← volume_disk, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsub : disk ⊆ E ∪ (disk ∩ cone u₁) ∪ (disk ∩ cone u₂) ∪ (disk ∩ cone u₃) := by
      intro x hx
      simp only [hE, mem_union, mem_sdiff, mem_inter_iff]
      tauto
    calc volume disk ≤ volume (E ∪ (disk ∩ cone u₁) ∪ (disk ∩ cone u₂) ∪ (disk ∩ cone u₃)) :=
          measure_mono hsub
      _ ≤ volume E + volume (disk ∩ cone u₁) + volume (disk ∩ cone u₂) +
          volume (disk ∩ cone u₃) := by
          refine (measure_union_le _ _).trans ?_
          gcongr
          refine (measure_union_le _ _).trans ?_
          gcongr
          exact measure_union_le _ _
      _ ≤ volume E + ENNReal.ofReal (Real.pi / 24) + ENNReal.ofReal (Real.pi / 24) +
          ENNReal.ofReal (Real.pi / 24) := by
          gcongr
          exacts [volume_disk_inter_cone_le hu₁, volume_disk_inter_cone_le hu₂,
            volume_disk_inter_cone_le hu₃]
      _ = _ := by simp only [add_assoc]
  · rw [← hU]
    exact measure_mono (union_subset (union_subset (union_subset (sdiff_subset.trans hD) hW₁Ω)
      hW₂Ω) hW₃Ω)
  · have hsum := sqrt_three_le_sum_norm h₁₂ h₁₃ h₂₃
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs1 : 1.7320508 < Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg 3]
    linarith [Real.pi_gt_d6]

/-- A closed disk of radius `1/2` is a nonempty convex set of diameter `1`. -/
private theorem isUnitDiameterConvexSet_disk : IsUnitDiameterConvexSet disk := by
  refine ⟨nonempty_closedBall.2 (by norm_num), convex_closedBall _ _, ?_⟩
  rw [diam_closedBall_eq (0 : Plane) (by norm_num)]
  norm_num

/-- The distance between two points of the plane in coordinates. -/
private theorem dist_coord (x y : Plane) :
    dist x y = Real.sqrt ((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_coord]
  simp

/-- The vertices of an equilateral triangle of side `1`. -/
private noncomputable def triA : Plane := WithLp.toLp 2 ![0, 0]

private noncomputable def triB : Plane := WithLp.toLp 2 ![1, 0]

private noncomputable def triC : Plane := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]

private theorem dist_triA_triB : dist triA triB = 1 := by
  rw [dist_coord, triA, triB, vec_zero, vec_zero, vec_one, vec_one]
  norm_num

private theorem dist_triA_triC : dist triA triC = 1 := by
  rw [dist_coord, triA, triC, vec_zero, vec_zero, vec_one, vec_one, Real.sqrt_eq_one]
  linear_combination (1 / 4) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

private theorem dist_triB_triC : dist triB triC = 1 := by
  rw [dist_coord, triB, triC, vec_zero, vec_zero, vec_one, vec_one, Real.sqrt_eq_one]
  linear_combination (1 / 4) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- An equilateral triangle of side `1` is a nonempty convex set of diameter `1`. -/
private theorem isUnitDiameterConvexSet_triangle :
    IsUnitDiameterConvexSet (convexHull ℝ ({triA, triB, triC} : Set Plane)) := by
  refine ⟨⟨triA, subset_convexHull ℝ _ (by simp)⟩, convex_convexHull ℝ _, ?_⟩
  rw [convexHull_diam]
  refine le_antisymm (diam_le_of_forall_dist_le zero_le_one ?_)
    (dist_triA_triB ▸ dist_le_diam_of_mem (Set.toFinite _).isBounded (by simp) (by simp))
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;>
    simp [dist_triA_triB, dist_triA_triC, dist_triB_triC, dist_comm triB triA,
      dist_comm triC triA, dist_comm triC triB]

end Helpers

@[expose] public noncomputable section

/-- **Statement of Elekes's disk-and-triangle lower bound.** This is the proposition that the
Lebesgue universal covering constant (the infimum of the areas of universal convex covers) is at
least $0.8257$.

The bound comes from simultaneously covering a disk and an equilateral triangle of diameter $1$. -/
def elekes1994DiskTriangleLowerBound : Prop :=
  ENNReal.ofReal 0.8257 ≤ lebesgueUniversalCoveringConstant

/-- **Elekes's disk-and-triangle lower bound.** The Lebesgue universal covering constant (the
infimum of the areas of universal convex covers) is at least $0.8257$.

Source: Elekes (1994), disk and equilateral triangle lower bound. -/
public theorem elekes1994DiskTriangleLowerBound_holds : elekes1994DiskTriangleLowerBound
    := by
  refine le_sInf ?_
  rintro _ ⟨Ω, hΩ, rfl⟩
  obtain ⟨e₁, he₁⟩ := hΩ.2.2 _ isUnitDiameterConvexSet_disk
  obtain ⟨e₂, he₂⟩ := hΩ.2.2 _ isUnitDiameterConvexSet_triangle
  rw [IsometryEquiv.image_closedBall] at he₁
  set c := e₁ 0
  have hD : disk ⊆ (fun x => c + x) ⁻¹' Ω := by
    intro x hx
    apply he₁
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa using hx
  have hmem : ∀ X ∈ ({triA, triB, triC} : Set Plane), -c + e₂ X ∈ (fun x => c + x) ⁻¹' Ω := by
    intro X hX
    rw [mem_preimage, add_neg_cancel_left]
    exact he₂ (mem_image_of_mem _ (subset_convexHull ℝ _ hX))
  have hdist : ∀ X Y : Plane, dist X Y = 1 → ‖(-c + e₂ X) - (-c + e₂ Y)‖ = 1 := by
    intro X Y hXY
    rw [show (-c + e₂ X) - (-c + e₂ Y) = e₂ X - e₂ Y by abel, ← dist_eq_norm, e₂.dist_eq, hXY]
  rw [planarArea, ← measure_preimage_add volume c Ω]
  exact bound_of_disk_triangle (hΩ.2.1.translate_preimage_right c) hD (hmem _ (by simp))
    (hmem _ (by simp)) (hmem _ (by simp)) (hdist _ _ dist_triA_triB) (hdist _ _ dist_triA_triC)
    (hdist _ _ dist_triB_triC)

end

end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
