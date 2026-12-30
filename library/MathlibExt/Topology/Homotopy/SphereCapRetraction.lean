/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! # A local cylinder retraction at a marked sphere point -/

noncomputable section
open Set Metric Function Filter Topology
open scoped unitInterval

namespace SphereTracks
variable {E : Type*} [NormedAddCommGroup E]
local notation "S" => sphere (0 : E) 1

private def chord (a : S) (p : I × S) : ℝ := dist p.2 a

private theorem continuous_chord (a : S) : Continuous (chord a) :=
  continuous_snd.dist continuous_const

-- Positive slack means that the point has crossed onto the vertical segment.
private def slack (a : S) (R : ℝ) (p : I × S) := (p.1 : ℝ) * R - (1 + (p.1 : ℝ)) * chord a p

private theorem continuous_slack (a : S) (R : ℝ) : Continuous (slack a R) := by
  unfold slack chord; fun_prop

private def scale (a : S) (R : ℝ) (p : I × S) : ℝ := min 1 (max 0 (-slack a R p / chord a p))

private lemma scale_mem (a : S) (R : ℝ) (p : I × S) : scale a R p ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

private lemma slack_low (a : S) {R : ℝ} (p : I × S)
    (h : R ≤ chord a p) : slack a R p ≤ -chord a p := by
  unfold slack; nlinarith [mul_le_mul_of_nonneg_left h p.1.2.1]

variable [NormedSpace ℝ E]

private def delta (a : S) (R : ℝ) (p : I × S) := scale a R p • (p.2.val - a.val)

private lemma delta_le (a : S) (R : ℝ) (p : I × S) : ‖delta a R p‖ ≤ chord a p := by
  rw [delta, norm_smul, Real.norm_eq_abs, abs_of_nonneg (scale_mem ..).1]
  change _ ≤ dist p.2.val a.val; rw [dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (scale_mem ..).2

private lemma continuous_delta (a : S) (R : ℝ) : Continuous (delta a R) := by
  -- The scalar quotient need not have a limit at the mark. Its vector offset does.
  apply continuous_iff_continuousAt.mpr; intro p; by_cases h : p.2 = a
  · have hzero : chord a p = 0 := by simp [chord, h]
    have dh : delta a R p = 0 := by simp [delta, h]
    change Tendsto _ _ (𝓝 (delta a R p)); rw [dh]; apply squeeze_zero_norm (delta_le a R)
    rw [← hzero]; exact (continuous_chord a).continuousAt
  · have ne : chord a p ≠ 0 := dist_ne_zero.mpr h
    have sc : ContinuousAt (scale a R) p := continuousAt_const.min
      (continuousAt_const.max ((continuous_slack a R).continuousAt.neg.div
        (continuous_chord a).continuousAt ne))
    exact sc.smul ((continuous_subtype_val.comp continuous_snd).sub continuous_const).continuousAt

private lemma delta_far (a : S) {R : ℝ} (hR : 0 < R) (p : I × S) (h : R ≤ chord a p) :
    delta a R p = p.2.val - a.val := by
  have q : 1 ≤ -slack a R p / chord a p := by
    apply (le_div_iff₀ (hR.trans_le h)).mpr; unfold slack
    nlinarith [mul_le_mul_of_nonneg_left h p.1.2.1]
  simp [delta, scale, min_eq_left ((le_max_right _ _).trans' q)]

private def raw (a : S) (R : ℝ) (p : I × S) := a.val + delta a R p

private lemma raw_ne (a : S) {R : ℝ} (hR : 0 < R) (h1 : R ≤ 1) (p : I × S) : raw a R p ≠ 0 := by
  by_cases h : R ≤ chord a p
  · rw [raw, delta_far a hR p h, add_sub_cancel]; exact ne_of_mem_sphere p.2.property one_ne_zero
  · intro eq; have e : delta a R p = -a.val := by
      rw [raw] at eq; exact eq_neg_of_add_eq_zero_right eq
    have bd := delta_le a R p; rw [e, norm_neg, mem_sphere_zero_iff_norm.mp a.property] at bd
    exact h (h1.trans bd)

private def position (a : S) {R : ℝ} (hR : 0 < R) (h1 : R ≤ 1) : C(I × S, S) :=
  let v : C(I × S, ({0}ᶜ : Set E)) := ⟨fun p ↦ ⟨raw a R p, raw_ne a hR h1 p⟩,
    (continuous_const.add (continuous_delta a R)).subtype_mk (fun p ↦ raw_ne a hR h1 p)⟩
  ⟨fun p ↦ (homeomorphUnitSphereProd E (v p)).1,
    ((homeomorphUnitSphereProd E).continuous.comp v.continuous).fst⟩

private lemma pos_eq (a x : S) {R : ℝ} (hR : 0 < R) (h1 : R ≤ 1) {p : I × S}
    (h : raw a R p = x.val) : position a hR h1 p = x := by
  apply Subtype.ext; change (1 : ℝ) • (‖raw a R p‖⁻¹ • raw a R p) = x.val
  rw [h, mem_sphere_zero_iff_norm.mp x.property]; simp

private lemma pos_center (a : S) {R : ℝ} (hr : 0 < R) (h1 : R ≤ 1) (p : I × S)
    (h : 0 ≤ slack a R p) : position a hr h1 p = a := by
  apply pos_eq; have e : -slack a R p / chord a p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) dist_nonneg
  simp [raw, delta, scale, max_eq_left e]

private def clock (a : S) {R : ℝ} (p : I × S) : I := projIcc 0 1 zero_le_one (slack a R p / R)

/-- **A supported cylinder retraction at a point of the unit sphere.**
For a marked point on the unit sphere of a real normed space and any radius $0<R\le1$,
the cylinder retracts to time zero together with the segment over the mark. Outside the
open cap of chordal radius $R$ it is the time-zero projection.

Source: Derived here for the local control of the fixed-point homotopy posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
University Press, 2002; author's online edition, PDF dated 26 October 2022, §2.2, Exercise 6,
p. 155. -/
public theorem cap (a : S) {R : ℝ} (hr : 0 < R) (h1 : R ≤ 1) :
    ∃ F : C(I × S, I × S), (∀ x, F (0, x) = (0, x)) ∧ (∀ t, F (t, a) = (t, a)) ∧
      (∀ p, (F p).1 = 0 ∨ (F p).2 = a) ∧ ∀ p, R ≤ dist p.2 a → F p = (0, p.2) := by
  let τ : C(I × S, I) :=
    ⟨clock a (R := R), continuous_projIcc.comp ((continuous_slack a R).div_const R)⟩
  refine ⟨τ.prodMk (position a hr h1), ?_, ?_, ?_, ?_⟩
  · intro x; apply Prod.ext
    · change projIcc 0 1 zero_le_one (slack a R (0, x) / R) = 0
      apply projIcc_of_le_left zero_le_one
      apply div_nonpos_of_nonpos_of_nonneg _ hr.le; simp [slack, chord]
    · apply pos_eq; by_cases h : x = a
      · subst x; simp [raw, delta]
      · have hx : chord a (0, x) ≠ 0 := dist_ne_zero.mpr h
        have q : -slack a R (0, x) / chord a (0, x) = 1 := by simp [slack, hx]
        simp [raw, delta, scale, q]
  · intro t; have z : chord a (t, a) = 0 := dist_self _
    apply Prod.ext
    · change projIcc 0 1 zero_le_one (slack a R (t, a) / R) = t
      simp [slack, z, hr.ne', projIcc_of_mem zero_le_one t.property]
    · apply pos_eq; simp [raw, delta]
  · intro p; by_cases h : 0 ≤ slack a R p
    · exact Or.inr (pos_center a hr h1 p h)
    · left; apply projIcc_of_le_left zero_le_one
      exact div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hr.le
  · intro p hp; apply Prod.ext
    · apply projIcc_of_le_left zero_le_one; apply div_nonpos_of_nonpos_of_nonneg _ hr.le
      exact (slack_low a p hp).trans (neg_nonpos.mpr dist_nonneg)
    · apply pos_eq; simp [raw, delta_far a hr p hp]

end SphereTracks
end
