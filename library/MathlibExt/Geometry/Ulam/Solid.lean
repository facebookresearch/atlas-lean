/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Ulam.Moments
public import MathlibExt.Analysis.InnerProductSpace.DirichletSpectrum
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.LinearCombination

/-!
# The solid of revolution

Subtracting the square of the axial coordinate from the squared norm gives the sum of
squares of the remaining coordinates. This form makes invariance under isometries fixing
the axis immediate and separates the two sources of strict convexity.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam.Meridian

open MeasureTheory Set Filter Topology
open EuclideanLaplacian (unitBallVolume)
open scoped Real ContDiff RealInnerProductSpace

variable {n : ℕ} (m : Meridian n)
local notation "Space" => EuclideanSpace ℝ (Fin (n + 2))

/-- The solid whose sections perpendicular to coordinate zero are closed balls of
squared radius `m.F` over the axial interval of the meridian. -/
def solid : Set Space := {x | x 0 ∈ m.axis ∧ ‖x‖ ^ 2 - (x 0) ^ 2 ≤ m.F (x 0)}

/-- The nonnegative radius, extended by zero off the axial interval. -/
def radius (t : ℝ) : ℝ := m.axis.indicator (fun x => √(m.F x)) t

/-- The radius vanishes outside the axial interval by `Set.support_indicator_subset`. -/
theorem radius_support : Function.support m.radius ⊆ m.axis := by
  exact support_indicator_subset

/-- The radius is smooth on the open axial interval. -/
theorem radius_smooth : ContDiffOn ℝ ∞ m.radius (Ioo (-m.L) m.R) := by
  exact (m.smooth.sqrt fun _ h => (m.positive_inside h).ne').congr
    fun _ ht => indicator_of_mem (Ioo_subset_Icc_self ht) _

/-- The radius is concave including the endpoints of the axial interval. -/
theorem radius_concave : ConcaveOn ℝ m.axis m.radius := by
  refine ⟨m.strictly_concave.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := m.strictly_concave.1 hx hy ha hb hab
  simp only [radius, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hxy]
  exact (Real.strictConcaveOn_sqrt.concaveOn.2 (m.nonneg hx) (m.nonneg hy) ha hb hab).trans
    (Real.sqrt_le_sqrt (m.strictly_concave.concaveOn.2 hx hy ha hb hab))

/-- Subtracting the axial square gives the sum of the squares with positive index. -/
theorem transverse_norm (x : Space) : ‖x‖ ^ 2 - (x 0) ^ 2 = ∑ i > 0, (x i) ^ 2 := by
  have h : Finset.Ioi (0 : Fin (n + 2)) = Finset.univ.erase 0 := by
    ext i
    simp only [Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (Fin.zero_le i) h.symm⟩
  rw [EuclideanSpace.norm_sq_eq, h]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Finset.add_sum_erase Finset.univ (fun i => (x i) ^ 2) (Finset.mem_univ 0),
    add_sub_cancel_left]

/-- The solid in the defining coordinates of a body of revolution. -/
theorem solid_eq : m.solid = {x : Space | x 0 ∈ Icc (-m.L) m.R ∧
    ∑ i > 0, (x i) ^ 2 ≤ m.radius (x 0) ^ 2} := by
  ext x
  change x 0 ∈ m.axis ∧ _ ↔ x 0 ∈ m.axis ∧ _
  refine and_congr_right fun hx => ?_
  rw [radius, indicator_of_mem hx, Real.sq_sqrt (m.nonneg hx), transverse_norm]

private lemma axial_continuous : Continuous (fun x : Space => x 0) := PiLp.continuous_apply _ _ _

private lemma profile_continuous :
    Continuous (fun x : Space => m.F (projIcc (-m.L) m.R m.ordered.le (x 0))) :=
  m.continuousOn.domRestrict.comp (continuous_projIcc.comp axial_continuous)

/-- The solid is compact. -/
theorem compact : IsCompact m.solid := by
  have hclosed : IsClosed m.solid := by
    have he : m.solid = {x : Space | x 0 ∈ m.axis} ∩
        {x : Space | ‖x‖ ^ 2 - (x 0) ^ 2 ≤ m.F (projIcc (-m.L) m.R m.ordered.le (x 0))} := by
      ext x
      change x 0 ∈ m.axis ∧ _ ↔ x 0 ∈ m.axis ∧ _
      refine and_congr_right fun hx => ?_
      simp only [mem_ofPred_eq, projIcc_of_mem m.ordered.le hx]
    rw [he]
    exact (isClosed_Icc.preimage axial_continuous).inter
      (isClosed_le ((continuous_norm.pow 2).sub (axial_continuous.pow 2)) m.profile_continuous)
  have hc : ContinuousOn (fun t => m.F t + t ^ 2) m.axis :=
    m.continuousOn.add (continuous_id.pow 2).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine (isCompact_closedBall (0 : Space) √C).of_isClosed_subset hclosed ?_
  intro x hx
  have hle : m.F (x 0) + (x 0) ^ 2 ≤ C := (le_abs_self _).trans (hC _ hx.1)
  have hnorm : ‖x‖ ^ 2 ≤ C := by linarith [hx.2]
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hnorm)).mpr hnorm

private lemma transverse_nonneg (x : Space) : 0 ≤ ‖x‖ ^ 2 - (x 0) ^ 2 := by
  rw [transverse_norm]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma interior_of_lt {x : Space} (hx : x 0 ∈ m.axis)
    (hl : ‖x‖ ^ 2 - (x 0) ^ 2 < m.F (x 0)) : x ∈ interior m.solid := by
  have hpos := (transverse_nonneg x).trans_lt hl
  have hlt : -m.L < x 0 := hx.1.lt_of_ne fun he => by rw [← he, m.tips.1] at hpos; simp at hpos
  have hrt : x 0 < m.R := hx.2.lt_of_ne fun he => by rw [he, m.tips.2] at hpos; simp at hpos
  have h1 := (axial_continuous (n := n)).continuousAt (x := x) |>.eventually
    (Icc_mem_nhds hlt hrt)
  have h2 : ‖x‖ ^ 2 - (x 0) ^ 2 < m.F (projIcc (-m.L) m.R m.ordered.le (x 0)) := by
    rw [projIcc_of_mem m.ordered.le hx]
    exact hl
  have ho := isOpen_lt ((continuous_norm.pow 2).sub ((axial_continuous (n := n)).pow 2))
    m.profile_continuous
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h1, ho.mem_nhds h2] with y hy hy'
  refine ⟨hy, ?_⟩
  change ‖y‖ ^ 2 - (y 0) ^ 2 < m.F (projIcc (-m.L) m.R m.ordered.le (y 0)) at hy'
  rw [projIcc_of_mem m.ordered.le hy] at hy'
  exact hy'.le

/-- The origin is an interior point of the solid. -/
theorem zero_inside : (0 : Space) ∈ interior m.solid := by
  have hx : (0 : Space) 0 ∈ Ioo (-m.L) m.R := ⟨neg_neg_of_pos m.L_pos, m.R_pos⟩
  apply m.interior_of_lt (Ioo_subset_Icc_self hx)
  simpa using m.positive_inside hx

private lemma quadratic_combo (x y : Space) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 - ((a • x + b • y) 0) ^ 2 =
      a * (‖x‖ ^ 2 - (x 0) ^ 2) + b * (‖y‖ ^ 2 - (y 0) ^ 2) -
        a * b * (‖x - y‖ ^ 2 - ((x - y) 0) ^ 2) := by
  have he : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have he' : (x - y) 0 = x 0 - y 0 := rfl
  rw [he, he', norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
  rw [show b = 1 - a by linarith]
  ring

/-- The solid is strictly convex, with interior taken in the ambient Euclidean space. -/
theorem strictly_convex : StrictConvex ℝ m.solid := by
  intro x hx y hy hne a b ha hb hab
  have hmem := m.strictly_concave.1 hx.1 hy.1 ha.le hb.le hab
  apply m.interior_of_lt hmem
  rw [quadratic_combo x y ha hb hab]
  have hle := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le)
    (mul_le_mul_of_nonneg_left hy.2 hb.le)
  change _ < m.F (a • x 0 + b • y 0)
  by_cases h : x 0 = y 0
  · have hpos : 0 < ‖x - y‖ ^ 2 - ((x - y) 0) ^ 2 := by
      have hh : (x - y) 0 = 0 := sub_eq_zero.mpr h
      rw [hh, zero_pow (by decide : 2 ≠ 0), sub_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    refine (sub_lt_self _ (mul_pos (mul_pos ha hb) hpos)).trans_le ?_
    exact hle.trans (m.strictly_concave.concaveOn.2 hx.1 hy.1 ha.le hb.le hab)
  · refine lt_of_le_of_lt (sub_le_self _ (mul_nonneg (mul_pos ha hb).le
      (transverse_nonneg (x - y)))) ?_
    exact hle.trans_lt (m.strictly_concave.2 hx.1 hy.1 h ha hb hab)

section Coordinates

local notation "E" d:arg => EuclideanSpace ℝ (Fin d)

private def insertCoord (d : ℕ) : (ℝ × E d) ≃ᵐ E (d + 1) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ))

private lemma insertCoord_preserving (d : ℕ) :
    MeasurePreserving (insertCoord d) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0)
      volume (volume.prod volume) := measurePreserving_piFinSuccAbove _ 0
  exact (h1.trans (h2.symm _)).trans
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).symm _)

private lemma insertCoord_zero {d : ℕ} (x : ℝ) (z : E d) : insertCoord d (x, z) 0 = x := by
  change Fin.insertNth (α := fun _ : Fin (d + 1) => ℝ) 0 x
    (fun i : Fin d => z i) (0 : Fin (d + 1)) = x
  rw [Fin.insertNth_apply_same]

private lemma insertCoord_succ {d : ℕ} (x : ℝ) (z : E d) (i : Fin d) :
    insertCoord d (x, z) i.succ = z i := by
  change Fin.insertNth (α := fun _ : Fin (d + 1) => ℝ) 0 x (fun j : Fin d => z j) i.succ = z i
  rw [← Fin.zero_succAbove, Fin.insertNth_apply_succAbove]

private lemma insertCoord_norm {d : ℕ} (x : ℝ) (z : E d) :
    ‖insertCoord d (x, z)‖ ^ 2 = x ^ 2 + ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp only [insertCoord_zero, insertCoord_succ, Real.norm_eq_abs, sq_abs]

private def assemble (x y : ℝ) (z : E n) : Space :=
  insertCoord (n + 1) (x, insertCoord n (y, z))

private lemma split_integral {f : Space → ℝ} (hf : Integrable f) :
    (∫ v, f v) = ∫ x : ℝ, ∫ y : ℝ, ∫ z : E n, f (assemble x y z) := by
  have h := insertCoord_preserving (n + 1)
  refine (h.integral_comp (insertCoord _).measurableEmbedding f).symm.trans
    ((integral_prod _ (h.integrable_comp_of_integrable hf)).trans ?_)
  apply integral_congr_ae
  filter_upwards [(h.integrable_comp_of_integrable hf).prod_right_ae] with x hx
  have hg := insertCoord_preserving n
  exact ((hg.integral_comp (insertCoord _).measurableEmbedding
    (fun w => f (insertCoord (n + 1) (x, w)))).symm).trans
    (integral_prod _ (hg.integrable_comp_of_integrable hx))

/-- The lower part of the solid cut by the prescribed line of slope `s`. -/
def cap (s : ℝ) : Set Space := m.solid ∩ {v | v 1 ≤ m.line s (v 0)}

/-- The part below any one of the prescribed planes is compact. -/
theorem cap_compact (s : ℝ) : IsCompact (m.cap s) := by
  have h1 : Continuous (fun v : Space => v 1) := PiLp.continuous_apply _ _ _
  exact m.compact.inter_right (isClosed_le h1
    ((continuous_const.mul axial_continuous).add continuous_const))

private lemma cap_fiber (hn : 0 < n) (s x y p q c : ℝ) :
    let f := (m.cap s).indicator (fun v : Space => p * v 0 + q * v 1 + c)
    let g := fun z : E n => f (assemble x y z)
    Integrable g ∧ (∫ z, g z) =
      m.axis.indicator (fun t => (Iic (m.line s t)).indicator
        (fun w => (p * t + q * w + c) * m.density t w * unitBallVolume n) y) x := by
  intro f g
  have hzero (z : E n) : assemble x y z 0 = x := insertCoord_zero _ _
  have hone (z : E n) : assemble x y z 1 = y :=
    (insertCoord_succ x (insertCoord n (y, z)) 0).trans (insertCoord_zero _ _)
  have he (z : E n) : assemble x y z ∈ m.cap s ↔
      x ∈ m.axis ∧ y ≤ m.line s x ∧ ‖z‖ ^ 2 ≤ m.F x - y ^ 2 := by
    have hnorm : ‖assemble x y z‖ ^ 2 = x ^ 2 + (y ^ 2 + ‖z‖ ^ 2) := by
      rw [assemble, insertCoord_norm, insertCoord_norm]
    simp only [cap, solid, mem_inter_iff, mem_ofPred_eq, hzero, hone, hnorm,
      add_sub_cancel_left, le_sub_iff_add_le', and_left_comm, and_comm]
  have hz (h : ¬(x ∈ m.axis ∧ y ≤ m.line s x ∧ 0 ≤ m.F x - y ^ 2)) : g = 0 := by
    funext z
    exact indicator_of_notMem (show assemble x y z ∉ m.cap s from fun hm => by
      obtain ⟨hx, hy, hle⟩ := (he z).mp hm
      exact h ⟨hx, hy, (sq_nonneg _).trans hle⟩) _
  by_cases hx : x ∈ m.axis
  · rw [indicator_of_mem hx]
    by_cases hy : y ∈ Iic (m.line s x)
    · rw [indicator_of_mem hy, m.density_eq hx]
      by_cases hd : 0 ≤ m.F x - y ^ 2
      · let B := Metric.closedBall (0 : E n) √(m.F x - y ^ 2)
        have hb : IsCompact B := isCompact_closedBall _ _
        have hg : g = B.indicator (fun _ => p * x + q * y + c) := by
          funext z
          simp only [g, f, indicator, he, hx, show y ≤ m.line s x from hy, true_and,
            hzero, hone, B, Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) hd]
        rw [hg, integral_indicator hb.measurableSet, setIntegral_const]
        unfold B
        rw [Measure.addHaar_real_closedBall volume _ (Real.sqrt_nonneg _), finrank_euclideanSpace,
          Fintype.card_fin, smul_eq_mul, unitBallVolume]
        exact ⟨(continuousOn_const.integrableOn_compact hb).integrable_indicator hb.measurableSet,
          by ring⟩
      · rw [hz (fun h => hd h.2.2), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hd)]
        simp [zero_pow hn.ne']
    · rw [indicator_of_notMem hy, hz (fun h => hy h.2.1)]
      simp
  · rw [indicator_of_notMem hx, hz (fun h => hx h.1)]
    simp

private lemma cap_slab (hn : 0 < n) (s x p q c : ℝ) :
    let f := fun t => (m.cap t).indicator (fun v : Space => p * v 0 + q * v 1 + c)
    (∫ y : ℝ, ∫ z : E n, (f s - f 0) (assemble x y z)) =
      m.axis.indicator (fun t => (∫ y in (0 : ℝ)..m.line s t,
        (p * t + q * y + c) * m.density t y) * unitBallVolume n) x := by
  intro f
  have hh (y : ℝ) (t : ℝ) := m.cap_fiber hn t x y p q c
  by_cases hx : x ∈ m.axis
  · let w (y : ℝ) := (p * x + q * y + c) * m.density x y * unitBallVolume n
    have hi : Integrable w := by
      have h := m.continuous_density.uncurry_left x
      have hc : Continuous w := by unfold w; fun_prop
      apply hc.integrable_of_hasCompactSupport
      apply HasCompactSupport.intro (isCompact_Icc (a := -√(m.F x)) (b := √(m.F x)))
      intro y hy
      have he : m.F x - y ^ 2 ≤ 0 := by
        by_contra! hlt
        have ht := sub_pos.mp hlt
        exact hy ⟨(neg_lt.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact ht))).le,
          (Real.lt_sqrt_of_sq_lt ht).le⟩
      simp [w, m.density_eq hx, Real.sqrt_eq_zero_of_nonpos he, zero_pow hn.ne']
    have he (y : ℝ) : (∫ z : E n, (f s - f 0) (assemble x y z)) =
        (Iic (m.line s x)).indicator w y - (Iic (m.line 0 x)).indicator w y := by
      simp only [Pi.sub_apply, f]
      rw [integral_sub (hh y s).1 (hh y 0).1, (hh y s).2, (hh y 0).2,
        indicator_of_mem hx, indicator_of_mem hx]
    simp_rw [he]
    rw [indicator_of_mem hx, integral_sub (hi.indicator measurableSet_Iic)
      (hi.indicator measurableSet_Iic), integral_indicator measurableSet_Iic,
      integral_indicator measurableSet_Iic,
      intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
      show m.line 0 x = 0 by simp [line, (intercept_values m.e).1]]
    exact intervalIntegral.integral_mul_const _ _
  · have he (y : ℝ) : (∫ z : E n, (f s - f 0) (assemble x y z)) = 0 := by
      simp only [Pi.sub_apply, f]
      rw [integral_sub (hh y s).1 (hh y 0).1, (hh y s).2, (hh y 0).2,
        indicator_of_notMem hx, indicator_of_notMem hx, sub_zero]
    simp_rw [he]
    rw [indicator_of_notMem hx, integral_zero]

/-- For positive transverse dimension, the difference of the integrals of any affine
function of the first two coordinates over the tilted and horizontal caps is given by
the oriented slab integral times the transverse unit-ball volume. -/
theorem cap_difference (hn : 0 < n) (s p q c : ℝ) :
    (∫ v in m.cap s, p * v 0 + q * v 1 + c) - (∫ v in m.cap 0, p * v 0 + q * v 1 + c) =
      m.change p q c s * unitBallVolume n := by
  let f (v : Space) := p * v 0 + q * v 1 + c
  have hc : Continuous f := ((continuous_const.mul axial_continuous).add
    (continuous_const.mul (PiLp.continuous_apply _ _ _))).add continuous_const
  have hi (t : ℝ) : Integrable ((m.cap t).indicator f) :=
    (hc.continuousOn.integrableOn_compact (m.cap_compact t)).integrable_indicator
      (m.cap_compact t).measurableSet
  change (∫ v in m.cap s, f v) - (∫ v in m.cap 0, f v) = _
  rw [← integral_indicator (m.cap_compact s).measurableSet,
    ← integral_indicator (m.cap_compact 0).measurableSet, ← integral_sub (hi s) (hi 0)]
  refine (split_integral ((hi s).sub (hi 0))).trans ?_
  simp_rw [show ∀ x : ℝ, (∫ y : ℝ, ∫ z : E n,
    ((m.cap s).indicator f - (m.cap 0).indicator f) (assemble x y z)) = _ from
      fun x => m.cap_slab hn s x p q c]
  rw [integral_indicator (show MeasurableSet m.axis from measurableSet_Icc), axis,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le m.ordered.le,
    intervalIntegral.integral_mul_const]
  rfl

end Coordinates

end MathlibExt.Geometry.UlamWanted.Ulam.Meridian
