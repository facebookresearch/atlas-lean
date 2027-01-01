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

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Elekes's regular-polygon lower bound

The theorem `elekes1994RegularPolygonLowerBound_holds` uses the disk of diameter one
and the regular polygons with 3, 9, and 27 vertices. Averaging support values in
three equally spaced directions cancels the translation of each polygon. Sums of
segments contained in the disk turn the integrated support bound into an area bound.

## References

* György Elekes, *Generalized breadths, circular Cantor sets, and the least area UCC*,
  Discrete Comput. Geom. 12 (1994), 439–449, Corollary 5.
-/

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped Pointwise BigOperators

section Helpers

/-! ## The unit-diameter polygons -/

private def direction (θ : ℝ) : Plane :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma inner_direction (θ φ : ℝ) :
    inner ℝ (direction θ) (direction φ) = Real.cos (θ - φ) := by
  simp [direction, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub, mul_comm]

private lemma norm_direction (θ : ℝ) : ‖direction θ‖ = 1 := by
  have hs : ‖direction θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_direction, sub_self, Real.cos_zero]
  nlinarith [norm_nonneg (direction θ)]

private def polygonAngle (k : ℕ) (i : Fin (2 * k + 1)) : ℝ :=
  2 * Real.pi * i.val / (2 * (k : ℝ) + 1)

private def halfGap (k : ℕ) : ℝ :=
  Real.pi / (2 * (2 * (k : ℝ) + 1))

private lemma cos_halfGap_pos {k : ℕ} (hk : 0 < k) : 0 < Real.cos (halfGap k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp := Real.pi_pos
  apply Real.cos_pos_of_mem_Ioo
  change -(Real.pi / 2) < halfGap k ∧ halfGap k < Real.pi / 2
  constructor
  · exact (by linarith : -(Real.pi / 2) < 0).trans (by unfold halfGap; positivity)
  · unfold halfGap
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith

private def polygonRadius (k : ℕ) : ℝ :=
  (2 * Real.cos (halfGap k))⁻¹

private def polygonVertex (k : ℕ) (i : Fin (2 * k + 1)) : Plane :=
  polygonRadius k • direction (polygonAngle k i)

private def oppositeIndex (k : ℕ) : Fin (2 * k + 1) :=
  ⟨k, by omega⟩

private lemma angle_opposite (k : ℕ) :
    polygonAngle k (oppositeIndex k) = Real.pi - 2 * halfGap k := by
  simp only [polygonAngle, oppositeIndex, halfGap]
  field_simp
  ring

private lemma cos_angle_sub_ge (k : ℕ) (i j : Fin (2 * k + 1)) :
    Real.cos (polygonAngle k (oppositeIndex k)) ≤
      Real.cos (polygonAngle k i - polygonAngle k j) := by
  wlog hij : j.val ≤ i.val generalizing i j
  · rw [← Real.cos_neg (polygonAngle k i - polygonAngle k j), neg_sub]
    exact this j i (Nat.le_of_not_ge hij)
  have hi : (i.val : ℝ) < 2 * (k : ℝ) + 1 := by exact_mod_cast i.isLt
  have hj : (0 : ℝ) ≤ j.val := by positivity
  have hp := Real.pi_pos
  have hd : 0 < 2 * (k : ℝ) + 1 := by positivity
  have hangle : polygonAngle k (oppositeIndex k) ≤ Real.pi := by
    rw [angle_opposite]
    have : 0 ≤ halfGap k := by unfold halfGap; positivity
    linarith
  have hdiff : polygonAngle k i - polygonAngle k j =
      2 * Real.pi * ((i.val : ℝ) - j.val) / (2 * (k : ℝ) + 1) := by
    unfold polygonAngle
    ring
  by_cases h : i.val ≤ j.val + k
  · refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ hangle ?_
    · rw [hdiff]
      have hge : (j.val : ℝ) ≤ i.val := by exact_mod_cast hij
      exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hge)) hd.le
    · rw [hdiff]
      apply (div_le_div_iff_of_pos_right hd).2
      change _ ≤ 2 * Real.pi * (k : ℝ)
      have hk : (i.val : ℝ) ≤ (j.val : ℝ) + k := by exact_mod_cast h
      gcongr
      linarith
  · rw [← Real.cos_two_pi_sub (polygonAngle k i - polygonAngle k j)]
    have hdiff' : 2 * Real.pi - (polygonAngle k i - polygonAngle k j) =
        2 * Real.pi * (2 * (k : ℝ) + 1 - i.val + j.val) / (2 * (k : ℝ) + 1) := by
      rw [hdiff]
      field_simp
      ring
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ hangle ?_
    · rw [hdiff']
      apply div_nonneg _ hd.le
      apply mul_nonneg (by positivity)
      linarith
    · rw [hdiff']
      apply (div_le_div_iff_of_pos_right hd).2
      change _ ≤ 2 * Real.pi * (k : ℝ)
      have hk : j.val + k + 1 ≤ i.val := by omega
      have hk' : (j.val : ℝ) + k + 1 ≤ i.val := by exact_mod_cast hk
      gcongr
      linarith

private lemma dist_polygonVertex_sq (k : ℕ) (i j : Fin (2 * k + 1)) :
    dist (polygonVertex k i) (polygonVertex k j) ^ 2 =
      2 * polygonRadius k ^ 2 *
        (1 - Real.cos (polygonAngle k i - polygonAngle k j)) := by
  rw [dist_eq_norm, norm_sub_sq_real]
  simp only [polygonVertex, norm_smul, norm_direction, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_direction]
  ring

private lemma opposite_chord_sq {k : ℕ} (hk : 0 < k) :
    2 * polygonRadius k ^ 2 *
      (1 - Real.cos (polygonAngle k (oppositeIndex k))) = 1 := by
  rw [angle_opposite, Real.cos_pi_sub, Real.cos_two_mul]
  unfold polygonRadius
  field_simp [(cos_halfGap_pos hk).ne']
  ring

private lemma polygon_unitDiameter {k : ℕ} (hk : 0 < k) :
    IsUnitDiameterConvexSet (convexHull ℝ (range (polygonVertex k))) := by
  have hfin := finite_range (polygonVertex k)
  refine ⟨(range_nonempty _).mono (subset_convexHull ℝ _), convex_convexHull ℝ _, ?_⟩
  rw [convexHull_diam]
  apply le_antisymm
  · apply diam_le_of_forall_dist_le zero_le_one
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hsq : dist (polygonVertex k i) (polygonVertex k j) ^ 2 ≤ 1 := by
      rw [dist_polygonVertex_sq]
      calc
        _ ≤ 2 * polygonRadius k ^ 2 *
            (1 - Real.cos (polygonAngle k (oppositeIndex k))) := by
          gcongr
          exact cos_angle_sub_ge k i j
        _ = 1 := opposite_chord_sq hk
    nlinarith [dist_nonneg (x := polygonVertex k i) (y := polygonVertex k j)]
  · let j : Fin (2 * k + 1) := ⟨0, by omega⟩
    have hj : polygonAngle k j = 0 := by simp [polygonAngle, j]
    have hsq : dist (polygonVertex k (oppositeIndex k)) (polygonVertex k j) ^ 2 = 1 := by
      rw [dist_polygonVertex_sq, hj, sub_zero, opposite_chord_sq hk]
    have hdist := dist_le_diam_of_mem hfin.isBounded
      (mem_range_self (oppositeIndex k)) (mem_range_self j)
    nlinarith [dist_nonneg (x := polygonVertex k (oppositeIndex k)) (y := polygonVertex k j)]

/-! ## Threefold support averages and angular intervals -/

private def turn : ℝ := 2 * Real.pi / 3

private lemma direction_sum (θ : ℝ) :
    direction θ + direction (θ + turn) + direction (θ - turn) = 0 := by
  have hcos : Real.cos turn = -1 / 2 := by
    rw [show turn = Real.pi - Real.pi / 3 by unfold turn; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  ext i
  fin_cases i <;>
    simp [direction, PiLp.add_apply, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub,
      hcos] <;> ring

private def supportValue (K : Set Plane) (θ : ℝ) : ℝ :=
  sSup ((fun x => inner ℝ (direction θ) x) '' K)

private lemma le_supportValue {K : Set Plane} (hK : IsCompact K) (θ : ℝ)
    {x : Plane} (hx : x ∈ K) :
    inner ℝ (direction θ) x ≤ supportValue K θ :=
  le_csSup (hK.image (continuous_const.inner continuous_id)).bddAbove ⟨x, hx, rfl⟩

private def meanSupport (K : Set Plane) (θ : ℝ) : ℝ :=
  (supportValue K θ + supportValue K (θ + turn) + supportValue K (θ - turn)) / 3

/-- Averaging over a threefold orbit cancels the common translation of its vertices. -/
private lemma cos_le_meanSupport {K : Set Plane} (hK : IsCompact K)
    (θ φ R : ℝ) (c : Plane)
    (h₀ : c + R • direction φ ∈ K)
    (h₁ : c + R • direction (φ + turn) ∈ K)
    (h₂ : c + R • direction (φ - turn) ∈ K) :
    R * Real.cos (θ - φ) ≤ meanSupport K θ := by
  have hsum := congrArg (fun u : Plane => inner ℝ u c) (direction_sum θ)
  simp only [inner_add_left, inner_zero_left] at hsum
  have hl := le_supportValue hK θ h₀
  have hm := le_supportValue hK (θ + turn) h₁
  have hr := le_supportValue hK (θ - turn) h₂
  simp only [inner_add_right, real_inner_smul_right, inner_direction] at hl hm hr
  rw [show θ + turn - (φ + turn) = θ - φ by ring] at hm
  rw [show θ - turn - (φ - turn) = θ - φ by ring] at hr
  unfold meanSupport
  linarith

private lemma exists_int_period_shift (a b d : ℝ) (hd : 0 < d) :
    ∃ j : ℤ, a ≤ b + j * d ∧ b + j * d < a + d := by
  let j := ⌈(a - b) / d⌉
  have hl := (div_le_iff₀ hd).1 (Int.le_ceil ((a - b) / d))
  have hu := Int.ceil_lt_add_one ((a - b) / d)
  have hu' : (j : ℝ) < (a - b + d) / d := by
    rw [add_div, div_self hd.ne']
    exact hu
  refine ⟨j, ?_, ?_⟩
  · linarith
  · linarith [(lt_div_iff₀ hd).1 hu']

/-- In a period of length `18 * d`, the large interval has length `9 * d`.
One interval of length `3 * d` and two of length `d` fit in the remaining
half, for any phases of the lattices with spacings `6 * d` and `2 * d`. -/
private lemma disjoint_cap_intervals (a b c d : ℝ) (hd : 0 < d) :
    ∃ i j l : ℤ,
      let m := b + (i : ℝ) * (6 * d)
      let n := c + (j : ℝ) * (2 * d)
      let p := c + (l : ℝ) * (2 * d)
      a + 9 * d ≤ m ∧ m + 3 * d ≤ a + 18 * d ∧
      a + 9 * d ≤ n ∧ n + d ≤ p ∧ p + d ≤ a + 18 * d ∧
      (p + d ≤ m ∨ m + 3 * d ≤ n ∨ (n + d ≤ m ∧ m + 3 * d ≤ p)) := by
  obtain ⟨i, hm, hm'⟩ := exists_int_period_shift (a + 9 * d) b (6 * d) (by positivity)
  obtain ⟨j, hn, hn'⟩ := exists_int_period_shift (a + 9 * d) c (2 * d) (by positivity)
  by_cases hafter : b + (i : ℝ) * (6 * d) + 3 * d ≤ c + (j : ℝ) * (2 * d) + 4 * d
  · refine ⟨i, j + 2, j + 3, hm, by linarith, ?_⟩
    push_cast
    exact ⟨by linarith, by linarith, by linarith, Or.inr (Or.inl (by linarith))⟩
  by_cases hbefore : c + (j : ℝ) * (2 * d) + 3 * d ≤ b + (i : ℝ) * (6 * d)
  · refine ⟨i, j, j + 1, hm, by linarith, hn, ?_⟩
    push_cast
    exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · refine ⟨i, j, j + 3, hm, by linarith, hn, ?_⟩
    push_cast
    exact ⟨by linarith, by linarith, Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩

private lemma integral_cap_excess (a c : ℝ) (ha : Real.cos a ≠ 0) :
    (∫ t in c - a..c + a, (2 * Real.cos a)⁻¹ * Real.cos (t - c) - 1 / 2) =
      Real.tan a - a := by
  have hc : Continuous (fun t : ℝ => (2 * Real.cos a)⁻¹ * Real.cos (t - c)) := by fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (intervalIntegrable_const), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right Real.cos, integral_cos,
    intervalIntegral.integral_const]
  rw [show c + a - c = a by ring, show c - a - c = -a by ring, Real.sin_neg,
    Real.tan_eq_sin_div_cos]
  simp only [smul_eq_mul]
  field_simp [ha]
  ring

/-! ## Area increments from adding segments -/

private def verticalSegment (r : ℝ) : Set (ℝ × ℝ) :=
  Prod.mk 0 '' Icc (-r) r

private lemma compact_vertical_slice {K : Set (ℝ × ℝ)} (hK : IsCompact K) (x : ℝ) :
    IsCompact (Prod.mk x ⁻¹' K) := by
  have h : Prod.mk x ⁻¹' K = Prod.snd '' (K ∩ Prod.fst ⁻¹' {x}) := by
    ext y
    constructor
    · intro hy
      exact ⟨(x, y), ⟨hy, rfl⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨hzw, hz⟩, rfl⟩
      change z = x at hz
      simpa only [mem_preimage, hz] using hzw
  rw [h]
  exact (hK.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

private lemma convex_vertical_slice {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (x : ℝ) :
    Convex ℝ (Prod.mk x ⁻¹' K) := by
  intro y hy z hz a b ha hb hab
  have h := hK (x := (x, y)) (y := (x, z)) hy hz ha hb hab
  have hx : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
  change Prod.mk x (a • y + b • z) ∈ K
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx] using h

private lemma vertical_slice_add {K : Set (ℝ × ℝ)} (x r : ℝ) :
    Prod.mk x ⁻¹' (K + verticalSegment r) = (Prod.mk x ⁻¹' K) + Icc (-r) r := by
  ext y
  constructor
  · rintro ⟨⟨u, v⟩, huv, _, ⟨t, ht, rfl⟩, heq⟩
    have hu : u = x := by simpa using congrArg Prod.fst heq
    rw [hu] at huv
    exact ⟨v, huv, t, ht, congrArg Prod.snd heq⟩
  · rintro ⟨v, hv, t, ht, rfl⟩
    exact ⟨(x, v), hv, (0, t), ⟨t, ht, rfl⟩, by simp⟩

private lemma add_symmetric_Icc {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    Icc a b + Icc (-r) r = Icc (a - r) (b + r) := by
  ext y
  constructor
  · rintro ⟨x, hx, t, ht, rfl⟩
    exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
  · intro hy
    have hy' : a - r ≤ y ∧ y ≤ b + r := hy
    rcases le_or_gt a (y - r) with h | h
    · exact ⟨y - r, ⟨h, by linarith⟩, r, ⟨by linarith, le_rfl⟩, by ring⟩
    · exact ⟨a, ⟨le_rfl, hab⟩, y - a, ⟨by linarith, by linarith⟩, by ring⟩

/-- For a compact convex planar set, adding a vertical segment increases the area by the length of
the segment times the length of the horizontal projection of the set. -/
private lemma volume_add_verticalSegment {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r) :
    volume (K + verticalSegment r) =
      volume K + ENNReal.ofReal (2 * r) * volume (Prod.fst '' K) := by
  classical
  have hseg : IsCompact (verticalSegment r) :=
    isCompact_Icc.image (continuous_const.prodMk continuous_id)
  change (volume.prod volume) (K + verticalSegment r) =
    (volume.prod volume) K + _
  rw [Measure.prod_apply (hK.add hseg).isClosed.measurableSet,
    Measure.prod_apply hK.isClosed.measurableSet]
  have hslice (x : ℝ) :
      volume (Prod.mk x ⁻¹' (K + verticalSegment r)) =
        volume (Prod.mk x ⁻¹' K) +
          (Prod.fst '' K).indicator (fun _ => ENNReal.ofReal (2 * r)) x := by
    rw [vertical_slice_add]
    by_cases hx : x ∈ Prod.fst '' K
    · rw [indicator_of_mem hx]
      obtain ⟨⟨y, z⟩, hyz, rfl⟩ := hx
      have hne : (Prod.mk y ⁻¹' K).Nonempty := ⟨z, hyz⟩
      have hinterval := eq_Icc_of_connected_compact
        ((convex_vertical_slice hconv y).isConnected hne) (compact_vertical_slice hK y)
      have hab : sInf (Prod.mk y ⁻¹' K) ≤ sSup (Prod.mk y ⁻¹' K) := by
        have hne' := hne
        rwa [hinterval, nonempty_Icc] at hne'
      rw [hinterval, add_symmetric_Icc hab hr, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hab) (by positivity)]
      congr 1
      ring
    · have he : Prod.mk x ⁻¹' K = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun y hy => hx ⟨(x, y), hy, rfl⟩
      rw [he, empty_add, measure_empty, indicator_of_notMem hx, add_zero]
  simp_rw [hslice]
  rw [lintegral_add_left (measurable_measure_prodMk_left hK.isClosed.measurableSet),
    lintegral_indicator_const (hK.image continuous_fst).isClosed.measurableSet]

private def perpendicularDirections (θ : ℝ) : Fin 2 → Plane :=
  ![direction θ, direction (θ + Real.pi / 2)]

private lemma orthonormal_perpendicularDirections (θ : ℝ) :
    Orthonormal ℝ (perpendicularDirections θ) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [perpendicularDirections, inner_direction, norm_direction,
      show θ - (θ + Real.pi / 2) = -(Real.pi / 2) by ring,
      show θ + Real.pi / 2 - θ = Real.pi / 2 by ring]

private def directionBasis (θ : ℝ) : OrthonormalBasis (Fin 2) ℝ Plane :=
  OrthonormalBasis.mk (orthonormal_perpendicularDirections θ)
    ((orthonormal_perpendicularDirections θ).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp : Fintype.card (Fin 2) = Module.finrank ℝ Plane)).ge

private lemma directionBasis_apply (θ : ℝ) (i : Fin 2) :
    directionBasis θ i = perpendicularDirections θ i :=
  congrFun (OrthonormalBasis.coe_mk _ _) i

private def rotatedCoords (θ : ℝ) : Plane ≃L[ℝ] ℝ × ℝ :=
  (directionBasis θ).repr.toContinuousLinearEquiv.trans
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ))

private lemma rotatedCoords_fst (θ : ℝ) (x : Plane) :
    (rotatedCoords θ x).1 = inner ℝ (direction θ) x := by
  change (directionBasis θ).repr x 0 = _
  rw [OrthonormalBasis.repr_apply_apply, directionBasis_apply]
  rfl

private lemma rotatedCoords_snd (θ : ℝ) (x : Plane) :
    (rotatedCoords θ x).2 = inner ℝ (direction (θ + Real.pi / 2)) x := by
  change (directionBasis θ).repr x 1 = _
  rw [OrthonormalBasis.repr_apply_apply, directionBasis_apply]
  rfl

private lemma measurePreserving_rotatedCoords (θ : ℝ) :
    MeasurePreserving (rotatedCoords θ) volume volume :=
  ((volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).comp
      (directionBasis θ).repr.measurePreserving

private def normalSegment (θ r : ℝ) : Set Plane :=
  (fun t : ℝ => t • direction (θ + Real.pi / 2)) '' Icc (-r) r

private lemma compact_normalSegment (θ r : ℝ) : IsCompact (normalSegment θ r) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

private lemma convex_normalSegment (θ r : ℝ) : Convex ℝ (normalSegment θ r) :=
  (convex_Icc (-r) r).linear_image
    (LinearMap.toSpanSingleton ℝ Plane (direction (θ + Real.pi / 2)))

private lemma zero_mem_normalSegment (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ∈ normalSegment θ r :=
  ⟨0, ⟨by linarith, hr⟩, zero_smul ℝ _⟩

private lemma image_normalSegment (θ r : ℝ) :
    rotatedCoords θ '' normalSegment θ r = verticalSegment r := by
  rw [normalSegment, verticalSegment, image_image]
  congr 1
  funext t
  apply Prod.ext
  · simp [rotatedCoords_fst, inner_direction,
      show θ - (θ + Real.pi / 2) = -(Real.pi / 2) by ring]
  · simp [rotatedCoords_snd, norm_direction]

private lemma volume_rotatedCoords_image (θ : ℝ) {K : Set Plane} (hK : IsCompact K) :
    volume (rotatedCoords θ '' K) = volume K := by
  have hm := measurePreserving_rotatedCoords θ
  have hc := hK.image (rotatedCoords θ).continuous
  rw [← hm.measure_preimage hc.isClosed.measurableSet.nullMeasurableSet,
    preimage_image_eq _ (rotatedCoords θ).injective]

private lemma volume_add_normalSegment {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (K + normalSegment θ r) =
      volume K + ENNReal.ofReal (2 * r) *
        volume ((fun x => inner ℝ (direction θ) x) '' K) := by
  have hcompact := hK.add (compact_normalSegment θ r)
  rw [← volume_rotatedCoords_image θ hcompact]
  have himage : rotatedCoords θ '' (K + normalSegment θ r) =
      (rotatedCoords θ '' K) + (rotatedCoords θ '' normalSegment θ r) := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, mem_image_of_mem _ ha, _, mem_image_of_mem _ hb, (map_add _ a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add _ a b⟩
  rw [himage, image_normalSegment,
    volume_add_verticalSegment (hK.image (rotatedCoords θ).continuous)
      (hconv.linear_image (rotatedCoords θ).toLinearMap) hr,
    volume_rotatedCoords_image θ hK, image_image]
  simp only [rotatedCoords_fst]

private def projectionWidth (K : Set Plane) (θ : ℝ) : ℝ :=
  (volume ((fun x => inner ℝ (direction θ) x) '' K)).toReal

private lemma projectionWidth_nonneg (K : Set Plane) (θ : ℝ) :
    0 ≤ projectionWidth K θ := ENNReal.toReal_nonneg

private lemma projectionWidth_mono {K L : Set Plane} (hL : IsCompact L) (hKL : K ⊆ L) (θ : ℝ) :
    projectionWidth K θ ≤ projectionWidth L θ :=
  ENNReal.toReal_mono ((hL.image (continuous_const.inner continuous_id)).measure_lt_top.ne)
    (measure_mono (image_mono hKL))

private def segmentSum (θ : ℕ → ℝ) (r : ℝ) : ℕ → Set Plane
  | 0 => {0}
  | n + 1 => segmentSum θ r n + normalSegment (θ n) r

private lemma compact_segmentSum (θ : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    IsCompact (segmentSum θ r n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih => exact ih.add (compact_normalSegment _ _)

private lemma convex_segmentSum (θ : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    Convex ℝ (segmentSum θ r n) := by
  induction n with
  | zero => exact convex_singleton _
  | succ n ih => exact ih.add (convex_normalSegment _ _)

private lemma zero_mem_segmentSum (θ : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ∈ segmentSum θ r n := by
  induction n with
  | zero => exact mem_singleton 0
  | succ n ih => exact ⟨0, ih, 0, zero_mem_normalSegment _ hr, add_zero _⟩

private lemma volume_add_segmentSum {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (θ : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (volume K).toReal + 2 * r * (∑ i ∈ Finset.range n, projectionWidth K (θ i)) ≤
      (volume (K + segmentSum θ r n)).toReal := by
  induction n with
  | zero => simp [segmentSum]
  | succ n ih =>
    let L := K + segmentSum θ r n
    have hL : IsCompact L := hK.add (compact_segmentSum θ r n)
    have hLc : Convex ℝ L := hconv.add (convex_segmentSum θ r n)
    have hproj : volume ((fun x => inner ℝ (direction (θ n)) x) '' L) ≠ ⊤ :=
      (hL.image (continuous_const.inner continuous_id)).measure_lt_top.ne
    have hsub : K ⊆ L := fun x hx => ⟨x, hx, 0, zero_mem_segmentSum θ hr n, add_zero _⟩
    rw [segmentSum, ← add_assoc, volume_add_normalSegment hL hLc _ hr,
      ENNReal.toReal_add hL.measure_lt_top.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hproj),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Finset.sum_range_succ, mul_add,
      ← add_assoc]
    exact add_le_add ih
      (mul_le_mul_of_nonneg_left (projectionWidth_mono hL hsub _) (by positivity))

private lemma segmentSum_inner_le (θ : ℕ → ℝ) {r : ℝ} (n : ℕ) (t : ℝ)
    {x : Plane} (hx : x ∈ segmentSum θ r n) :
    inner ℝ (direction t) x ≤
      r * ∑ i ∈ Finset.range n, |Real.cos (t - (θ i + Real.pi / 2))| := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := hx
    simp [hx0]
  | succ n ih =>
    rcases hx with ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩
    have hc' : |c| ≤ r := abs_le.mpr hc
    have h : c * Real.cos (t - (θ n + Real.pi / 2)) ≤
        r * |Real.cos (t - (θ n + Real.pi / 2))| := by
      calc
        _ ≤ |c * Real.cos (t - (θ n + Real.pi / 2))| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; gcongr
    simpa only [inner_add_right, real_inner_smul_right, inner_direction, Finset.sum_range_succ,
      mul_add] using add_le_add (ih hu) h

private lemma segmentSum_mul (θ : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (r : ℝ) (n : ℕ) :
    segmentSum θ (q * r) n = q • segmentSum θ r n := by
  induction n with
  | zero => simp [segmentSum]
  | succ n ih =>
    rw [segmentSum, segmentSum, ih, smul_add]
    congr 1
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(t / q) • direction (θ n + Real.pi / 2), ⟨t / q, ?_, rfl⟩, ?_⟩
      · exact ⟨(le_div_iff₀ hq).2 (by linarith [ht.1]),
          (div_le_iff₀ hq).2 (by linarith [ht.2])⟩
      · change q • ((t / q) • direction (θ n + Real.pi / 2)) = _
        rw [smul_smul, show q * (t / q) = t by field_simp]
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨q * t, ⟨?_, ?_⟩, (smul_smul _ _ _).symm⟩
      · have h := mul_le_mul_of_nonneg_left ht.1 hq.le
        linarith
      · exact mul_le_mul_of_nonneg_left ht.2 hq.le

/-- Let `K` be compact and convex and contain the closed disk of radius `1/2` at the origin.
If the sum of these centred segments of half-length `r ≥ 0` lies in that disk, the area of `K`
is at least `r` times the sum of its perpendicular projection lengths. -/
private lemma sum_projectionWidth_le_area {K : Set Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hball : closedBall 0 (1 / 2) ⊆ K)
    (θ : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ)
    (hZ : segmentSum θ r n ⊆ closedBall 0 (1 / 2)) :
    r * (∑ i ∈ Finset.range n, projectionWidth K (θ i)) ≤ (volume K).toReal := by
  let A := (volume K).toReal
  let S := r * (∑ i ∈ Finset.range n, projectionWidth K (θ i))
  change S ≤ A
  by_contra! h
  let q := (S - A) / (A + 1)
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hq : 0 < q := div_pos (sub_pos.mpr h) (by positivity)
  have hscale : K + q • segmentSum θ r n ⊆ (1 + q) • K := by
    rintro _ ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩
    have hs : 0 < 1 + q := by positivity
    refine ⟨(1 / (1 + q)) • x + (q / (1 + q)) • z,
      hconv hx (hball (hZ hz)) (by positivity) (by positivity) (by field_simp), ?_⟩
    change (1 + q) • ((1 / (1 + q)) • x + (q / (1 + q)) • z) = x + q • z
    rw [smul_add, smul_smul, smul_smul,
      show (1 + q) * (1 / (1 + q)) = 1 by field_simp,
      show (1 + q) * (q / (1 + q)) = q by field_simp, one_smul]
  have hscaled : IsCompact ((1 + q) • K) :=
    hK.image (show Continuous (fun x : Plane => (1 + q) • x) by fun_prop)
  have hfinite : volume ((1 + q) • K) ≠ ⊤ := hscaled.measure_lt_top.ne
  have hmono := ENNReal.toReal_mono hfinite (measure_mono hscale)
  rw [← segmentSum_mul θ hq, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hmono
  have hsum := (volume_add_segmentSum hK hconv θ (mul_nonneg hq.le hr) n).trans hmono
  have hb : A + 2 * q * S ≤ (1 + q) ^ 2 * A := by
    dsimp [A, S]
    convert hsum using 1
    ring
  have hle : 2 * S ≤ (2 + q) * A := by
    apply le_of_mul_le_mul_left (a := q) _ hq
    nlinarith only [hb]
  have hqeq : q * (A + 1) = S - A := by
    dsimp [q]
    field_simp
  linarith

/-! ## Area from directional widths -/

private lemma norm_smul_direction_arg (x : Plane) :
    ∃ θ : ℝ, ‖x‖ • direction θ = x := by
  let z := Complex.orthonormalBasisOneI.repr.symm x
  have hnorm : ‖z‖ = ‖x‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map x
  have hx := Complex.orthonormalBasisOneI_repr_apply z
  have he : Complex.orthonormalBasisOneI.repr z = x :=
    Complex.orthonormalBasisOneI.repr.apply_symm_apply x
  rw [he] at hx
  have hx' : x = WithLp.toLp 2 ![z.re, z.im] := congrArg (WithLp.toLp 2) hx
  refine ⟨Complex.arg z, ?_⟩
  rw [← hnorm, hx']
  ext i
  fin_cases i
  · simp [direction, PiLp.smul_apply, smul_eq_mul]
  · simp [direction, PiLp.smul_apply, smul_eq_mul]

private lemma direction_add_pi (θ : ℝ) : direction (θ + Real.pi) = -direction θ := by
  ext i
  fin_cases i <;> simp [direction, Real.cos_add_pi, Real.sin_add_pi]

private lemma supportValue_attained {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (θ : ℝ) : ∃ x ∈ K, inner ℝ (direction θ) x = supportValue K θ :=
  (hK.image (continuous_const.inner continuous_id)).sSup_mem (hne.image _)

private lemma projectionWidth_eq {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) (θ : ℝ) :
    projectionWidth K θ = supportValue K θ + supportValue K (θ + Real.pi) := by
  let f : Plane →L[ℝ] ℝ := innerSL ℝ (direction θ)
  have hf (x : Plane) : f x = inner ℝ (direction θ) x := rfl
  have hcomp := hK.image f.continuous
  have hc : IsConnected (f '' K) :=
    (hconv.linear_image f.toLinearMap).isConnected (hne.image f)
  have hs : sSup (f '' K) = supportValue K θ := rfl
  obtain ⟨x, hx, hxs⟩ := supportValue_attained hK hne (θ + Real.pi)
  have hl : IsLeast (f '' K) (-supportValue K (θ + Real.pi)) := by
    refine ⟨⟨x, hx, ?_⟩, ?_⟩
    · rw [direction_add_pi, inner_neg_left] at hxs
      rw [hf, ← hxs, neg_neg]
    · rintro _ ⟨y, hy, rfl⟩
      have h := le_supportValue hK (θ + Real.pi) hy
      rw [direction_add_pi, inner_neg_left] at h
      rw [hf]
      linarith
  have hnonneg : 0 ≤ supportValue K θ + supportValue K (θ + Real.pi) := by
    have h := hl.2 ⟨x, hx, rfl⟩
    have h' := le_supportValue hK θ hx
    rw [hf] at h
    linarith
  change (volume (f '' K)).toReal = _
  rw [eq_Icc_of_connected_compact hc hcomp, hs, hl.csInf_eq, Real.volume_Icc, sub_neg_eq_add,
    ENNReal.toReal_ofReal hnonneg]

private lemma norm_direction_sub_le (θ φ : ℝ) :
    ‖direction θ - direction φ‖ ≤ |θ - φ| := by
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).1
  rw [norm_sub_sq_real, norm_direction, norm_direction, inner_direction, sq_abs]
  have h := Real.sin_sq_le_sq (x := (θ - φ) / 2)
  rw [Real.sin_sq_eq_half_sub, show 2 * ((θ - φ) / 2) = θ - φ by ring] at h
  nlinarith only [h]

private lemma abs_supportValue_sub_le {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    {B : ℝ} (hB : 0 ≤ B) (hnorm : ∀ x ∈ K, ‖x‖ ≤ B) (θ φ : ℝ) :
    |supportValue K θ - supportValue K φ| ≤ B * |θ - φ| := by
  have h (u v : ℝ) : supportValue K u - supportValue K v ≤ B * |u - v| := by
    obtain ⟨x, hx, he⟩ := supportValue_attained hK hne u
    have hv := le_supportValue hK v hx
    calc
      _ ≤ inner ℝ (direction u - direction v) x := by
        rw [inner_sub_left, he]
        linarith
      _ ≤ ‖direction u - direction v‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ |u - v| * B :=
        (mul_le_mul_of_nonneg_left (hnorm x hx) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (norm_direction_sub_le u v) hB)
      _ = _ := mul_comm _ _
  have h' := h φ θ
  rw [abs_sub_comm φ θ] at h'
  exact abs_le.2 ⟨by linarith, h θ φ⟩

private lemma abs_projectionWidth_sub_le {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) {B : ℝ}
    (hB : 0 ≤ B) (hnorm : ∀ x ∈ K, ‖x‖ ≤ B) (θ φ : ℝ) :
    |projectionWidth K θ - projectionWidth K φ| ≤ (2 * B) * |θ - φ| := by
  rw [projectionWidth_eq hK hconv hne, projectionWidth_eq hK hconv hne]
  have h₀ := abs_supportValue_sub_le hK hne hB hnorm θ φ
  have h₁ := abs_supportValue_sub_le hK hne hB hnorm (θ + Real.pi) (φ + Real.pi)
  rw [show θ + Real.pi - (φ + Real.pi) = θ - φ by ring] at h₁
  calc
    _ = |(supportValue K θ - supportValue K φ) +
          (supportValue K (θ + Real.pi) - supportValue K (φ + Real.pi))| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

private lemma continuous_of_abs_sub_le {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩)
    (fun x y => by
      change |f x - f y| ≤ L * |x - y|
      exact hf x y)).continuous

private lemma integral_le_grid_sum {f : ℝ → ℝ} {L d : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) (n : ℕ) :
    (∫ t in 0..(n : ℝ) * d, f t) ≤
      d * (∑ i ∈ Finset.range n, f ((i : ℝ) * d)) + L * (n * d) * d := by
  let a (i : ℕ) := (i : ℝ) * d
  have hcf := continuous_of_abs_sub_le hL hf
  rw [show (0 : ℝ) = a 0 by simp [a], ← intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (fun i _ => hcf.intervalIntegrable (a i) (a (i + 1)))]
  have hstep (i : ℕ) : a (i + 1) = a i + d := by simp [a, add_mul]
  have hb (i : ℕ) : (∫ t in a i..a (i + 1), f t) ≤ d * (f (a i) + L * d) := by
    have hai : a i ≤ a (i + 1) := by rw [hstep]; linarith
    have hmono := intervalIntegral.integral_mono_on (f := f) (μ := volume)
      (g := fun _ => f (a i) + L * d) hai (hcf.intervalIntegrable _ _) intervalIntegrable_const
      (fun t ht => by
        have ht' : t - a i ≤ d := by rw [hstep] at ht; linarith [ht.2]
        have h := (le_abs_self (f t - f (a i))).trans (hf t (a i))
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
        linarith [mul_le_mul_of_nonneg_left ht' hL])
    simpa [hstep, intervalIntegral.integral_const, smul_eq_mul, mul_add, mul_left_comm]
      using hmono
  calc
    _ ≤ ∑ i ∈ Finset.range n, d * (f (a i) + L * d) := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp [a, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; ring

private lemma grid_sum_le_integral {f : ℝ → ℝ} {L d : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) (n : ℕ) :
    d * (∑ i ∈ Finset.range n, f ((i : ℝ) * d)) ≤
      (∫ t in 0..(n : ℝ) * d, f t) + L * (n * d) * d := by
  have h := integral_le_grid_sum (f := fun x => -f x) hL hd (fun x y => by
    rw [neg_sub_neg, abs_sub_comm]
    exact hf x y) n
  simp only [intervalIntegral.integral_neg, Finset.sum_neg_distrib, mul_neg] at h
  linarith

private lemma integral_abs_cos (t : ℝ) :
    (∫ x in 0..2 * Real.pi, |Real.cos (t - (x + Real.pi / 2))|) = 4 := by
  let f (x : ℝ) := |Real.cos (t - (x + Real.pi / 2))|
  have hp : Function.Periodic f Real.pi := by
    intro x
    dsimp [f]
    rw [show t - (x + Real.pi + Real.pi / 2) = (t - (x + Real.pi / 2)) - Real.pi by ring,
      Real.cos_sub_pi, abs_neg]
  have hf : Continuous f := by unfold f; fun_prop
  change (∫ x in 0..2 * Real.pi, f x) = _
  rw [show 2 * Real.pi = 0 + (2 : ℤ) • Real.pi by simp [two_mul],
    hp.intervalIntegral_add_zsmul_eq 2 0 (fun _ _ => hf.intervalIntegrable _ _),
    hp.intervalIntegral_add_eq 0 (t - Real.pi),
    show t - Real.pi + Real.pi = t by ring]
  have hcos : ∀ x ∈ Icc (t - Real.pi) t, f x = Real.cos (x - (t - Real.pi / 2)) := by
    intro x hx
    unfold f
    rw [show t - (x + Real.pi / 2) = -(x - (t - Real.pi / 2)) by ring, Real.cos_neg]
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [intervalIntegral.integral_congr (fun x hx => hcos x (by
    rwa [uIcc_of_le (by linarith [Real.pi_pos])] at hx)),
    intervalIntegral.integral_comp_sub_right Real.cos, integral_cos,
    show t - (t - Real.pi / 2) = Real.pi / 2 by ring,
    show t - Real.pi - (t - Real.pi / 2) = -(Real.pi / 2) by ring,
    Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- The inscribed disk and a sequence of sums of segments give an area bound
in terms of the integral of the projection lengths. -/
private lemma integral_projectionWidth_le_area {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hball : closedBall 0 (1 / 2) ⊆ K) :
    (∫ θ in 0..2 * Real.pi, projectionWidth K θ) ≤ 8 * (volume K).toReal := by
  let A := (volume K).toReal
  let P := 2 * Real.pi
  let I := ∫ θ in 0..P, projectionWidth K θ
  change I ≤ 8 * A
  have hP : 0 < P := by dsimp [P]; positivity
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hne : K.Nonempty := ⟨0, hball (mem_closedBall_self (by norm_num))⟩
  obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * B + 2 * A) * (P * P) / (I - 8 * A))
  have hn' : (0 : ℝ) < n :=
    lt_of_le_of_lt (by positivity) hn
  let d := P / (n : ℝ)
  have hd : 0 < d := div_pos hP hn'
  have hnd : (n : ℝ) * d = P := by dsimp [d]; field_simp
  let r := d / (2 * (4 + P * d))
  have hr : 0 < r := by dsimp [r]; positivity
  have hZ : segmentSum (fun i => (i : ℝ) * d) r n ⊆ closedBall 0 (1 / 2) := by
    intro x hx
    obtain ⟨t, ht⟩ := norm_smul_direction_arg x
    have hinner := segmentSum_inner_le _ n t hx
    rw [← ht, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_direction,
      one_pow, mul_one] at hinner
    have hcos (u v : ℝ) : abs (|Real.cos (t - (u + Real.pi / 2))| -
        |Real.cos (t - (v + Real.pi / 2))|) ≤ (1 : ℝ) * |u - v| := by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ((Real.abs_cos_sub_cos_le _ _).trans ?_)
      rw [show t - (u + Real.pi / 2) - (t - (v + Real.pi / 2)) = v - u by ring,
        abs_sub_comm, one_mul]
    have hgrid := grid_sum_le_integral (L := 1) (by norm_num) hd.le hcos n
    rw [hnd, integral_abs_cos, one_mul] at hgrid
    have he : (4 + P * d) / (2 * (4 + P * d)) = (1 : ℝ) / 2 := by
      have hh : 0 < 4 + P * d := by positivity
      field_simp
    rw [mem_closedBall_zero_iff]
    refine hinner.trans ?_
    dsimp [r]
    rw [div_mul_eq_mul_div, ← he]
    exact div_le_div_of_nonneg_right hgrid (by positivity)
  have harea := sum_projectionWidth_le_area hK hconv hball _ hr.le n hZ
  have hgrid := integral_le_grid_sum (f := projectionWidth K) (L := 2 * B) (by positivity)
    hd.le (abs_projectionWidth_sub_le hK hconv hne hB.le hnorm) n
  rw [hnd] at hgrid
  change I ≤ d * (∑ i ∈ Finset.range n, projectionWidth K ((i : ℝ) * d)) + 2 * B * P * d at hgrid
  have harea' : d * (∑ i ∈ Finset.range n, projectionWidth K ((i : ℝ) * d)) ≤
      2 * (4 + P * d) * A := by
    dsimp [r] at harea
    rw [div_mul_eq_mul_div] at harea
    have hden : 0 < 2 * (4 + P * d) := by positivity
    rw [mul_comm (2 * (4 + P * d)) A]
    exact (div_le_iff₀ hden).mp harea
  have herr : (2 * B + 2 * A) * P * d < I - 8 * A := by
    change ((2 * B + 2 * A) * P) * (P / (n : ℝ)) < I - 8 * A
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hn').2 (by
      simpa only [mul_assoc, mul_comm (I - 8 * A)] using (div_lt_iff₀ (sub_pos.mpr h)).1 hn)
  have hsum : I ≤ 8 * A + (2 * B + 2 * A) * P * d := by
    nlinarith only [hgrid, harea']
  linarith

private lemma direction_periodic : Function.Periodic direction (2 * Real.pi) := by
  intro θ
  simp [direction, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma supportValue_periodic (K : Set Plane) :
    Function.Periodic (supportValue K) (2 * Real.pi) := by
  intro θ
  simp only [supportValue, direction_periodic θ]

private lemma meanSupport_periodic (K : Set Plane) : Function.Periodic (meanSupport K) turn := by
  intro θ
  have he : θ + turn + turn = θ - turn + 2 * Real.pi := by unfold turn; ring
  unfold meanSupport
  rw [he, supportValue_periodic K, add_sub_cancel_right]
  ring

private lemma area_ge_integral_meanSupport {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hball : closedBall 0 (1 / 2) ⊆ K) (a : ℝ) :
    (3 / 4 : ℝ) * (∫ θ in a..a + turn, meanSupport K θ) ≤ (volume K).toReal := by
  have hne : K.Nonempty := ⟨0, hball (mem_closedBall_self (by norm_num))⟩
  obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  have hsc := continuous_of_abs_sub_le hB.le (abs_supportValue_sub_le hK hne hB.le hnorm)
  have hs (d : ℝ) :
      (∫ θ in 0..2 * Real.pi, supportValue K (θ + d)) =
        ∫ θ in 0..2 * Real.pi, supportValue K θ := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) d,
      (supportValue_periodic K).intervalIntegral_add_eq d 0, zero_add]
  have hin : ∀ d : ℝ, Continuous (fun θ => supportValue K (θ + d)) :=
    fun d ↦ hsc.comp (by fun_prop)
  have hw := integral_projectionWidth_le_area hK hconv hball
  simp_rw [projectionWidth_eq hK hconv hne] at hw
  rw [intervalIntegral.integral_add (hsc.intervalIntegrable _ _)
    ((hin Real.pi).intervalIntegrable _ _), hs] at hw
  have hm : (∫ θ in 0..2 * Real.pi, meanSupport K θ) =
      ∫ θ in 0..2 * Real.pi, supportValue K θ := by
    have hneg : (∫ θ in 0..2 * Real.pi, supportValue K (θ - turn)) =
        ∫ θ in 0..2 * Real.pi, supportValue K θ := by simpa only [sub_eq_add_neg] using hs (-turn)
    have hnc : Continuous (fun θ => supportValue K (θ - turn)) := by
      simpa only [sub_eq_add_neg] using hin (-turn)
    have hsum : Continuous (fun θ => supportValue K θ + supportValue K (θ + turn)) :=
      hsc.add (hin turn)
    unfold meanSupport
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (hsum.intervalIntegrable _ _)
        (hnc.intervalIntegrable _ _),
      intervalIntegral.integral_add (hsc.intervalIntegrable _ _)
        ((hin turn).intervalIntegrable _ _),
      hs, hneg]
    ring
  have hmc : Continuous (meanSupport K) := by
    unfold meanSupport
    exact ((hsc.add (hin turn)).add (hsc.comp (by fun_prop))).div_const _
  have hperiod := (meanSupport_periodic K).intervalIntegral_add_zsmul_eq 3 0
    (fun _ _ => hmc.intervalIntegrable _ _)
  rw [(meanSupport_periodic K).intervalIntegral_add_eq 0 a] at hperiod
  rw [show 0 + (3 : ℤ) • turn = 2 * Real.pi by simp [turn]; ring] at hperiod
  rw [hperiod] at hm
  norm_num [zsmul_eq_mul] at hm
  linarith

/-! ## Congruent polygon copies in a compact cover -/

private lemma direction_decomp (α t : ℝ) :
    direction (α + t) =
      Real.cos t • direction α + Real.sin t • direction (α + Real.pi / 2) := by
  ext i
  fin_cases i <;>
    simp [direction, Real.cos_add, Real.sin_add, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma linearIsometry_direction (A : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ α : ℝ, (∀ t : ℝ, A (direction t) = direction (α + t)) ∨
      (∀ t : ℝ, A (direction t) = direction (α - t)) := by
  obtain ⟨α, hα⟩ := norm_smul_direction_arg (A (direction 0))
  simp only [LinearIsometryEquiv.norm_map, norm_direction, one_smul] at hα
  have hx : inner ℝ (direction α) (A (direction (Real.pi / 2))) = 0 := by
    rw [hα, LinearIsometryEquiv.inner_map_map, inner_direction, zero_sub, Real.cos_neg,
      Real.cos_pi_div_two]
  let c := (rotatedCoords α (A (direction (Real.pi / 2)))).2
  have hc : A (direction (Real.pi / 2)) = c • direction (α + Real.pi / 2) := by
    apply (rotatedCoords α).injective
    apply Prod.ext
    · simp [rotatedCoords_fst, hx, inner_direction,
        show α - (α + Real.pi / 2) = -(Real.pi / 2) by ring]
    · change c = _
      simp [rotatedCoords_snd, norm_direction]
  have habs : |c| = 1 := by
    have h := congrArg (fun x : Plane => ‖x‖) hc
    simpa [norm_smul, norm_direction] using h.symm
  have hcases : c = 1 ∨ c = -1 := by
    by_cases h : 0 ≤ c
    · exact Or.inl (by simpa [abs_of_nonneg h] using habs)
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)] at habs; linarith)
  have hA (t : ℝ) :
      A (direction t) = Real.cos t • direction α +
        Real.sin t • (c • direction (α + Real.pi / 2)) := by
    have hdecomp := direction_decomp 0 t
    rw [zero_add, zero_add] at hdecomp
    rw [hdecomp, map_add, map_smul, map_smul, ← hα, hc]
  refine ⟨α, ?_⟩
  rcases hcases with h | h
  · exact Or.inl (fun t => by rw [hA, h, one_smul, ← direction_decomp α t])
  · refine Or.inr (fun t => ?_)
    rw [hA, h, show α - t = α + (-t) by ring, direction_decomp α (-t)]
    simp

private lemma direction_int_angle (k : ℕ) (j : ℤ) :
    ∃ i : Fin (2 * k + 1), direction (polygonAngle k i) =
      direction ((j : ℝ) * (4 * halfGap k)) := by
  let n := 2 * k + 1
  have hn : 0 < (n : ℤ) := by dsimp [n]; positivity
  let r := j % (n : ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ hn.ne'
  have hr' : r < n := Int.emod_lt_of_pos _ hn
  let i : Fin (2 * k + 1) := ⟨r.toNat, by omega⟩
  have hi : (i.val : ℝ) = (r : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hr
  have hj : (j : ℝ) = (r : ℝ) + (↑(j / (n : ℤ)) : ℝ) * (2 * (k : ℝ) + 1) := by
    have h := Int.emod_add_ediv_mul j n
    exact_mod_cast h.symm
  have he : (j : ℝ) * (4 * halfGap k) =
      polygonAngle k i + (↑(j / (n : ℤ)) : ℝ) * (2 * Real.pi) := by
    rw [hj]
    unfold polygonAngle halfGap
    rw [hi]
    field_simp
    ring
  exact ⟨i, (direction_periodic.int_mul (j / (n : ℤ)) (polygonAngle k i)).symm.trans
    (congrArg direction he.symm)⟩

private lemma polygon_lattice {K : Set Plane} (k : ℕ) (e : Plane ≃ᵢ Plane)
    (he : e '' range (polygonVertex k) ⊆ K) :
    ∃ α : ℝ, ∀ j : ℤ,
      e 0 + polygonRadius k • direction (α + (j : ℝ) * (4 * halfGap k)) ∈ K := by
  obtain ⟨α, hα⟩ := linearIsometry_direction e.toRealLinearIsometryEquiv
  have hmem (i : Fin (2 * k + 1)) :
      e 0 + polygonRadius k • e.toRealLinearIsometryEquiv (direction (polygonAngle k i)) ∈ K := by
    have hp := he (mem_image_of_mem e (mem_range_self i))
    have hpoint : e 0 + polygonRadius k • e.toRealLinearIsometryEquiv
        (direction (polygonAngle k i)) = e (polygonVertex k i) := by
      rw [← map_smul, IsometryEquiv.toRealLinearIsometryEquiv_apply, polygonVertex]
      abel
    rw [hpoint]
    exact hp
  refine ⟨α, fun j => ?_⟩
  rcases hα with h | h
  · obtain ⟨i, hi⟩ := direction_int_angle k j
    have hv := hmem i
    rw [hi, h] at hv
    exact hv
  · obtain ⟨i, hi⟩ := direction_int_angle k (-j)
    have hv := hmem i
    rw [hi, h, Int.cast_neg, neg_mul, sub_neg_eq_add] at hv
    exact hv

private def polygonHalfIndex : Fin 3 → ℕ := ![1, 4, 13]

private lemma polygonHalfIndex_pos (i : Fin 3) : 0 < polygonHalfIndex i := by
  fin_cases i <;> norm_num [polygonHalfIndex]

private lemma exists_compact_polygon_cover {Ω : Set Plane} (hΩ : IsUniversalConvexCover Ω) :
    ∃ (K : Set Plane) (e : Fin 3 → Plane ≃ᵢ Plane),
      IsCompact K ∧ Convex ℝ K ∧ closedBall 0 (1 / 2) ⊆ K ∧
      (∀ i, e i '' range (polygonVertex (polygonHalfIndex i)) ⊆ K) ∧
      volume K ≤ planarArea Ω := by
  have hunit : IsUnitDiameterConvexSet (closedBall (0 : Plane) (1 / 2)) := by
    refine ⟨nonempty_closedBall.2 (by norm_num), convex_closedBall _ _, ?_⟩
    rw [diam_closedBall_eq _ (by norm_num)]
    norm_num
  obtain ⟨f, hf⟩ := hΩ.2.2 _ hunit
  let o := f 0
  rw [IsometryEquiv.image_closedBall] at hf
  choose g hg using fun i : Fin 3 => hΩ.2.2 _ (polygon_unitDiameter (polygonHalfIndex_pos i))
  let e (i : Fin 3) := (g i).trans (IsometryEquiv.subRight o)
  let U := (fun x : Plane => o + x) ⁻¹' Ω
  have hUc : Convex ℝ U := hΩ.2.1.translate_preimage_right o
  have hUb : closedBall 0 (1 / 2) ⊆ U := by
    intro x hx
    apply hf
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
    exact hx
  let V (i : Fin 3) := e i '' range (polygonVertex (polygonHalfIndex i))
  have hVU (i : Fin 3) : V i ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    change o + (g i x - o) ∈ Ω
    rw [show o + (g i x - o) = g i x by abel]
    exact hg i (mem_image_of_mem _ (subset_convexHull ℝ _ hx))
  have hVc : IsCompact (⋃ i, V i) :=
    isCompact_iUnion (fun i => (finite_range _).isCompact.image (e i).continuous)
  obtain ⟨R, hR⟩ := hVc.isBounded.exists_norm_le
  let S := U ∩ closedBall (0 : Plane) (max R (1 / 2))
  have hSc : Convex ℝ S := hUc.inter (convex_closedBall _ _)
  have hSb : closedBall 0 (1 / 2) ⊆ S :=
    fun x hx => ⟨hUb hx, closedBall_subset_closedBall (le_max_right _ _) hx⟩
  have hSV (i : Fin 3) : V i ⊆ S := fun x hx => ⟨hVU i hx, by
    rw [mem_closedBall_zero_iff]
    exact (hR x (mem_iUnion.2 ⟨i, hx⟩)).trans (le_max_left _ _)⟩
  refine ⟨closure S, e, ?_, hSc.closure, hSb.trans subset_closure,
    fun i => (hSV i).trans subset_closure, ?_⟩
  · exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_closedBall)
  · have hm : volume U = volume Ω :=
      (measurePreserving_add_left volume o).measure_preimage
        (hΩ.2.1.nullMeasurableSet volume)
    calc
      volume (closure S) ≤ volume (S ∪ frontier S) := by
        apply measure_mono
        intro x hx
        by_cases hs : x ∈ S
        · exact Or.inl hs
        · exact Or.inr ⟨hx, fun hi => hs (interior_subset hi)⟩
      _ ≤ volume S + volume (frontier S) := measure_union_le _ _
      _ ≤ planarArea Ω := by
        rw [hSc.addHaar_frontier volume, add_zero, planarArea, ← hm]
        exact measure_mono inter_subset_left

/-! ## Integrating the polygon contributions -/

private lemma tan_ge_cubic {x : ℝ} (hx0 : 0 ≤ x) (hx : x < Real.pi / 2) :
    x + x ^ 3 / 3 ≤ Real.tan x := by
  let f (t : ℝ) := Real.tan t - t - t ^ 3 / 3
  have hcos (t : ℝ) (ht : t ∈ Icc 0 x) : Real.cos t ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hx⟩).ne'
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 x) :
      HasDerivAt f (Real.tan t ^ 2 - t ^ 2) t := by
    have h := ((Real.hasDerivAt_tan (hcos t ht)).sub (hasDerivAt_id t)).sub
      ((hasDerivAt_pow 3 t).div_const 3)
    have h' : HasDerivAt f (1 / Real.cos t ^ 2 - 1 - 3 * t ^ 2 / 3) t := by
      simpa [f, Pi.sub_def, id_def] using h
    convert h' using 1
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos t ht]
    linarith [Real.sin_sq_add_cos_sq t]
  have hmono : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      exact sub_nonneg.mpr
        (pow_le_pow_left₀ ht'.1 (Real.le_tan ht'.1 (ht'.2.trans_lt hx)) 2)
  have h := hmono (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0) hx0
  simp only [f, Real.tan_zero, sub_zero, zero_pow (by decide : 3 ≠ 0), zero_div] at h
  linarith

private lemma three_polygon_numerical_bound :
    (0.8271 : ℝ) ≤ Real.pi / 4 +
      3 / 4 * (Real.tan (Real.pi / 6) - Real.pi / 6) +
      3 / 4 * (Real.tan (Real.pi / 18) - Real.pi / 18) +
      6 / 4 * (Real.tan (Real.pi / 54) - Real.pi / 54) := by
  have hpi := Real.pi_gt_d6
  have h18 : (3.141592 / 18 : ℝ) ^ 3 ≤ (Real.pi / 18) ^ 3 := by gcongr
  have h54 : (3.141592 / 54 : ℝ) ^ 3 ≤ (Real.pi / 54) ^ 3 := by gcongr
  have ht18 := tan_ge_cubic (x := Real.pi / 18) (by positivity) (by linarith)
  have ht54 := tan_ge_cubic (x := Real.pi / 54) (by positivity) (by linarith)
  have hs : Real.sqrt 3 ≤ 1.732051 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have ht6 : (1 : ℝ) / 1.732051 ≤ Real.tan (Real.pi / 6) := by
    rw [Real.tan_pi_div_six]
    exact one_div_le_one_div_of_le (by positivity) hs
  linarith

private lemma integral_cap_le_excess {K : Set Plane} (hK : IsCompact K)
    (k : ℕ) (hk : 0 < k) (α : ℝ) (c : Plane)
    (h : ∀ j : ℤ, c + polygonRadius k • direction (α + (j : ℝ) * (4 * halfGap k)) ∈ K)
    (m : ℤ) (hm : (m : ℝ) * (4 * halfGap k) = turn) (j : ℤ)
    (hc : Continuous (meanSupport K)) :
    Real.tan (halfGap k) - halfGap k ≤
      ∫ θ in (α + (j : ℝ) * (4 * halfGap k)) - halfGap k..
        (α + (j : ℝ) * (4 * halfGap k)) + halfGap k, meanSupport K θ - 1 / 2 := by
  let φ := α + (j : ℝ) * (4 * halfGap k)
  have hp : 0 ≤ halfGap k := by unfold halfGap; positivity
  have hplus : α + ((j + m : ℤ) : ℝ) * (4 * halfGap k) = φ + turn := by
    push_cast
    dsimp [φ]
    rw [add_mul, hm]
    ring
  have hminus : α + ((j - m : ℤ) : ℝ) * (4 * halfGap k) = φ - turn := by
    push_cast
    dsimp [φ]
    rw [sub_mul, hm]
    ring
  have h₁ := h (j + m)
  have h₂ := h (j - m)
  rw [hplus] at h₁
  rw [hminus] at h₂
  rw [← integral_cap_excess (halfGap k) φ (cos_halfGap_pos hk).ne']
  have hfc : Continuous (fun θ : ℝ => (2 * Real.cos (halfGap k))⁻¹ *
      Real.cos (θ - φ) - 1 / 2) := by fun_prop
  have hgc : Continuous (fun θ => meanSupport K θ - 1 / 2) :=
    hc.sub continuous_const
  refine intervalIntegral.integral_mono_on (by linarith) (hfc.intervalIntegrable _ _)
    (hgc.intervalIntegrable _ _) (fun θ _ => ?_)
  exact sub_le_sub_right (cos_le_meanSupport hK θ φ (polygonRadius k) c (h j) h₁ h₂) _

private lemma sum_four_intervalIntegrals_le {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ t, 0 ≤ f t) {a b x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (ha : a ≤ x₀) (h₀₁ : y₀ ≤ x₁) (h₁₂ : y₁ ≤ x₂)
    (h₂₃ : y₂ ≤ x₃) (hb : y₃ ≤ b) :
    (∫ t in x₀..y₀, f t) + (∫ t in x₁..y₁, f t) + (∫ t in x₂..y₂, f t) +
        (∫ t in x₃..y₃, f t) ≤ ∫ t in a..b, f t := by
  have hcat (x y z : ℝ) := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable x y) (hf.intervalIntegrable y z)
  have hgap {x y : ℝ} (h : x ≤ y) : 0 ≤ ∫ t in x..y, f t :=
    intervalIntegral.integral_nonneg h (fun t _ => hn t)
  have hle {x y z w : ℝ} (hxy : x ≤ y) (hzw : z ≤ w) :
      (∫ t in y..z, f t) ≤ ∫ t in x..w, f t := by
    linarith only [hgap hxy, hgap hzw, hcat x y z, hcat x z w]
  have hleft := hle ha (le_refl y₀)
  have hright := hle (le_refl x₃) hb
  have hg₁ := hgap h₀₁
  have hg₂ := hgap h₁₂
  have hg₃ := hgap h₂₃
  linarith only [hleft, hright, hg₁, hg₂, hg₃,
    hcat a y₀ x₁, hcat a x₁ y₁, hcat a y₁ x₂, hcat a x₂ y₂,
    hcat a y₂ x₃, hcat a x₃ b]

private lemma regularPolygon_area_bound {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hball : closedBall 0 (1 / 2) ⊆ K)
    (e : Fin 3 → Plane ≃ᵢ Plane) (he : ∀ i, e i '' range (polygonVertex (polygonHalfIndex i)) ⊆ K) :
    (0.8271 : ℝ) ≤ (volume K).toReal := by
  choose α hα using fun i : Fin 3 => polygon_lattice (polygonHalfIndex i) (e i) (he i)
  have h0 : K.Nonempty := ⟨0, hball (mem_closedBall_self (by norm_num))⟩
  obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  have hs := continuous_of_abs_sub_le hB.le (abs_supportValue_sub_le hK h0 hB.le hnorm)
  have hcs (q : ℝ) : Continuous (fun θ => supportValue K (θ + q)) := hs.comp (by fun_prop)
  have hcs' : Continuous (fun θ => supportValue K (θ - turn)) := hs.comp (by fun_prop)
  have hmc : Continuous (meanSupport K) :=
    ((hs.add (hcs turn)).add hcs').div_const _
  let F (θ : ℝ) : ℝ := meanSupport K θ - 1 / 2
  have hf : Continuous F := hmc.sub continuous_const
  have hbase (θ : ℝ) : 1 / 2 ≤ supportValue K θ := by
    have hmem : (1 / 2 : ℝ) • direction θ ∈ K := by
      apply hball
      rw [mem_closedBall_zero_iff, norm_smul, norm_direction]
      norm_num
    have hx := le_supportValue hK θ hmem
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_direction, one_pow, mul_one] at hx
  have hFn (θ : ℝ) : 0 ≤ F θ := by
    dsimp [F, meanSupport]
    linarith [hbase θ, hbase (θ + turn), hbase (θ - turn)]
  let d := Real.pi / 27
  have hd : 0 < d := by dsimp [d]; positivity
  let a := α 0 - 9 * d / 2
  let b := α 1 - 3 * d / 2
  let c := α 2 - d / 2
  obtain ⟨i, j, l, hmi, hma, hni, hnp, hpa, ho⟩ := disjoint_cap_intervals a b c d hd
  let m := b + (i : ℝ) * (6 * d)
  let n := c + (j : ℝ) * (2 * d)
  let p := c + (l : ℝ) * (2 * d)
  have cap (t : Fin 3) (q : ℤ) (hq : (q : ℝ) * (4 * halfGap (polygonHalfIndex t)) = turn)
      (j' : ℤ) := integral_cap_le_excess hK _ (polygonHalfIndex_pos t) (α t) (e t 0)
        (hα t) q hq j' hmc
  have eqTurn : 18 * d = turn := by dsimp [d, turn]; ring
  have hg₀ : Real.tan (Real.pi / 6) - Real.pi / 6 ≤ ∫ θ in a..a + 9 * d, F θ := by
    have h := cap 0 1 (by norm_num [polygonHalfIndex, halfGap, turn]; ring) 0
    have ha : a = α 0 - Real.pi / 6 := by dsimp [a, d]; ring
    have hb : a + 9 * d = α 0 + Real.pi / 6 := by dsimp [a, d]; ring
    rw [hb, ha]
    norm_num [polygonHalfIndex, halfGap, F] at h ⊢
    exact h
  have hg₁ : Real.tan (Real.pi / 18) - Real.pi / 18 ≤ ∫ θ in m..m + 3 * d, F θ := by
    have h := cap 1 3 (by norm_num [polygonHalfIndex, halfGap, turn]; ring) i
    have ha : m = α 1 + (i : ℝ) * (4 * (Real.pi / 18)) - Real.pi / 18 := by
      dsimp [m, b, d]; ring
    have hb : m + 3 * d = α 1 + (i : ℝ) * (4 * (Real.pi / 18)) + Real.pi / 18 := by
      dsimp [m, b, d]; ring
    rw [hb, ha]
    norm_num [polygonHalfIndex, halfGap, F] at h ⊢
    exact h
  have hg₂ (k : ℤ) :
      Real.tan (Real.pi / 54) - Real.pi / 54 ≤
        ∫ θ in c + (k : ℝ) * (2 * d)..(c + (k : ℝ) * (2 * d)) + d, F θ := by
    have h := cap 2 9 (by norm_num [polygonHalfIndex, halfGap, turn]; ring) k
    have ha : c + (k : ℝ) * (2 * d) =
        α 2 + (k : ℝ) * (4 * (Real.pi / 54)) - Real.pi / 54 := by dsimp [c, d]; ring
    have hb : c + (k : ℝ) * (2 * d) + d =
        α 2 + (k : ℝ) * (4 * (Real.pi / 54)) + Real.pi / 54 := by dsimp [c, d]; ring
    rw [hb, ha]
    norm_num [polygonHalfIndex, halfGap, F] at h ⊢
    exact h
  have hinter :
      Real.tan (Real.pi / 6) - Real.pi / 6 +
        (Real.tan (Real.pi / 18) - Real.pi / 18) +
        2 * (Real.tan (Real.pi / 54) - Real.pi / 54) ≤ ∫ θ in a..a + 18 * d, F θ := by
    rcases ho with ho | ho | ⟨ho₀, ho₁⟩
    · have hl := sum_four_intervalIntegrals_le hf hFn (x₀ := a) (y₁ := n + d)
        (y₂ := p + d) (y₃ := m + 3 * d) le_rfl hni hnp ho hma
      linarith only [hl, hg₀, hg₁, hg₂ j, hg₂ l]
    · have hl := sum_four_intervalIntegrals_le hf hFn (x₀ := a) (y₁ := m + 3 * d)
        (y₂ := n + d) (y₃ := p + d) le_rfl hmi ho hnp hpa
      linarith only [hl, hg₀, hg₁, hg₂ j, hg₂ l]
    · have hl := sum_four_intervalIntegrals_le hf hFn (x₀ := a) (y₁ := n + d)
        (y₂ := m + 3 * d) (y₃ := p + d) le_rfl hni ho₀ ho₁ hpa
      linarith only [hl, hg₀, hg₁, hg₂ j, hg₂ l]
  rw [eqTurn] at hinter
  have hF : (∫ θ in a..a + turn, F θ) =
      (∫ θ in a..a + turn, meanSupport K θ) - turn / 2 := by
    dsimp [F]
    rw [intervalIntegral.integral_sub (hmc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  rw [hF] at hinter
  have harea := area_ge_integral_meanSupport hK hconv hball a
  have ht : turn / 2 = Real.pi / 3 := by unfold turn; ring
  rw [ht] at hinter
  linarith only [hinter, harea, three_polygon_numerical_bound]

end Helpers

/-- **Statement of Elekes's regular-polygon lower bound.** This proposition states that the Lebesgue
universal covering constant, the infimum of the areas of the nonempty convex sets in the Euclidean
plane that contain a congruent copy of every nonempty convex planar set of diameter $1$, is at
least $0.8271$.

This is Elekes's finite-decimal lower bound, obtained using regular $3^j$-gons as well. -/
def elekes1994RegularPolygonLowerBound : Prop :=
  ENNReal.ofReal 0.8271 ≤ lebesgueUniversalCoveringConstant

/-- **Elekes's regular-polygon lower bound for Lebesgue's covering problem.** The Lebesgue universal
covering constant, the infimum of the areas of the nonempty convex sets in the Euclidean plane that
contain a congruent copy of every nonempty convex planar set of diameter $1$, is at least $0.8271$.

Source: Elekes (1994), additional regular polygon lower bound. -/
public theorem elekes1994RegularPolygonLowerBound_holds : elekes1994RegularPolygonLowerBound := by
  refine le_sInf ?_
  rintro _ ⟨Ω, hΩ, rfl⟩
  obtain ⟨K, e, hK, hconv, hball, he, hvol⟩ := exists_compact_polygon_cover hΩ
  have h := regularPolygon_area_bound hK hconv hball e he
  exact ((ENNReal.ofReal_le_ofReal h).trans_eq
    (ENNReal.ofReal_toReal hK.measure_lt_top.ne)).trans hvol

end

end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
