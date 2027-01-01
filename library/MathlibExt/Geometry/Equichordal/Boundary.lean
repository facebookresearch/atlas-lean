/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Equichordal.Bounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
# Comparison at the shifted argument

A rational multiplier kills both exceptional real points and infinity. For each power of
the exponential comparison function, any superlevel set above one is compact in the open
half-plane. The maximum principle then forces it to be empty. The multiplier disappears
when we let the power increase.
-/

open Complex Filter Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

namespace MathlibExt.Geometry.Equichordal

noncomputable section

local notation "U" => upperHalfPlaneSet

private def damp (z : ℂ) := (1 - z ^ 2) / (z + I) ^ 3

private lemma damp_bounds {z : ℂ} (hz : z ∈ U) :
    damp z ≠ 0 ∧ ‖damp z‖ ≤ 1 ∧ ‖damp z‖ * ‖z + I‖ ≤ 1 := by
  have hy : 0 < z.im := hz
  have h : 1 + ‖z‖ ^ 2 ≤ ‖z + I‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, I_re, I_im]
    linarith
  have h1 : 1 ≤ ‖z + I‖ := by nlinarith [sq_nonneg ‖z‖, norm_nonneg (z + I)]
  have hp := one_pos.trans_le h1
  have he : ‖damp z‖ * ‖z + I‖ ≤ 1 := by
    rw [damp, norm_div, norm_pow, div_mul_eq_mul_div, div_le_one (by positivity),
      pow_succ ‖z + I‖ 2]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) hp.le
    rw [norm_one, norm_pow]
    exact h
  refine ⟨div_ne_zero (sub_ne_zero.mpr ?_) (pow_ne_zero _ (norm_pos_iff.mp hp)),
    (le_mul_of_one_le_right (norm_nonneg _) h1).trans he, he⟩
  intro hsq
  rcases sq_eq_one_iff.mp hsq.symm with rfl | rfl <;> simp at hy

private lemma maximum {E : ℂ → ℂ} (hd : DifferentiableOn ℂ E U) {B : ℝ}
    (hb : ∀ z ∈ U, ‖E z‖ * ‖z + I‖ ≤ B)
    (hr : ∀ (x : ℝ) (u : ℕ → ℂ), (∀ n, u n ∈ U) → Tendsto u atTop (𝓝 (x : ℂ)) →
      ∀ r : ℝ, (∀ n, r ≤ ‖E (u n)‖) → r ≤ 1) {z : ℂ} (hz : z ∈ U) : ‖E z‖ ≤ 1 := by
  by_contra! hz'
  let s := {w | w ∈ U ∧ ‖E z‖ ≤ ‖E w‖}
  have hclosed : IsClosed s := by
    apply IsSeqClosed.isClosed
    intro u w hu ht
    have him : 0 ≤ w.im := ge_of_tendsto (continuous_im.continuousAt.tendsto.comp ht)
      (Eventually.of_forall fun n => le_of_lt (hu n).1)
    rcases him.eq_or_lt with hw | hw
    · have he : (w.re : ℂ) = w := Complex.ext rfl hw
      exact (hz'.not_ge (hr w.re u (fun n => (hu n).1) (by rwa [he]) _
        (fun n => (hu n).2))).elim
    exact ⟨hw, ge_of_tendsto ((hd.continuousOn.continuousAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw)).tendsto.comp ht).norm
      (Eventually.of_forall fun n => (hu n).2)⟩
  have hsub : s ⊆ closedBall 0 (B + 1) := by
    intro w hw
    have he := (le_mul_of_one_le_left (norm_nonneg (w + I))
      (hz'.le.trans hw.2)).trans (hb w hw.1)
    rw [mem_closedBall_zero_iff]
    simpa using (norm_sub_le (w + I) I).trans (add_le_add he (norm_I.le))
  have hcompact := isCompact_iff_isClosed_bounded.mpr
    ⟨hclosed, isBounded_closedBall.subset hsub⟩
  obtain ⟨v, hv, hmax⟩ := hcompact.exists_isMaxOn ⟨z, hz, le_rfl⟩
    (hd.continuousOn.norm.mono (show s ⊆ U from fun _ hw => hw.1))
  have hmax' : IsMaxOn (norm ∘ E) U v := by
    intro w hw
    rcases le_total ‖E z‖ ‖E w‖ with hl | hl
    · exact hmax ⟨hw, hl⟩
    exact hl.trans hv.2
  have he := norm_eqOn_of_isPreconnected_of_isMaxOn (convex_halfSpace_im_gt 0).isPreconnected
    isOpen_upperHalfPlaneSet hd hv.1 hmax'
  have hu : (↑(B + 2) : ℂ) + I ∈ U := by simp [upperHalfPlaneSet]
  have hbound := hsub (show (↑(B + 2) : ℂ) + I ∈ s from
    ⟨hu, hv.2.trans (show ‖E v‖ ≤ ‖E _‖ from (he hu).symm.le)⟩)
  have hh := (re_le_norm _).trans (mem_closedBall_zero_iff.mp hbound)
  simp at hh

private def peak (A : ℝ) (N : ℂ → ℂ) (b : Bool) (z : ℂ) :=
  Complex.exp (I * ((if b then 1 + z else 1 - z) * (N z - chord A z)))

private lemma peak_norm (A : ℝ) (N : ℂ → ℂ) (b : Bool) (z : ℂ) :
    ‖peak A N b z‖ = Real.exp (weight b z (N z) - weight b z (chord A z)) := by
  rw [peak, norm_exp, I_mul_re, mul_sub, sub_im, neg_sub, weight, weight, neg_sub_neg]

private lemma scalar {A x : ℝ} (ha : 0 < A) (a : ℂ)
    (hn : ∀ b, 0 ≤ weight b x a) (hp : weight true x a * weight false x a ≤ A ^ 2)
    (b : Bool) : (x ^ 2 < 1 → weight b x a ≤ weight b x (chord A x)) ∧
    (1 < x ^ 2 → weight b x a = 0) := by
  have hw (b : Bool) (a : ℂ) : weight b x a = (if b then 1 + x else 1 - x) * -a.im := by
    cases b <;> simp [weight, mul_im]
  have he : (1 - x ^ 2) * (-a.im) ^ 2 = weight true x a * weight false x a := by
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    ring
  constructor
  · intro hx
    have ht := sub_pos.mpr hx
    have hle : -a.im ≤ A / √(1 - x ^ 2) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ht)]
      have e : (-a.im * √(1 - x ^ 2)) ^ 2 ≤ A ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht.le, mul_comm, he]
        exact hp
      nlinarith
    rw [hw, hw, chord_real A x hx, neg_neg]
    apply mul_le_mul_of_nonneg_left hle
    split <;> nlinarith
  · intro hx
    have hnonneg : 0 ≤ (1 - x ^ 2) * (-a.im) ^ 2 := he.symm ▸ mul_nonneg (hn true) (hn false)
    have hz : -a.im = 0 := by
      by_contra hn'
      exact hnonneg.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr hx) (sq_pos_of_ne_zero hn'))
    rw [hw, hz, mul_zero]

variable {A m : ℝ} {W N : ℂ → ℂ}

private lemma limit_weight {x : ℝ} {u : ℕ → ℂ} {a : ℂ} (b : Bool)
    (hu : Tendsto u atTop (𝓝 (x : ℂ))) (hn : Tendsto (fun n => N (u n)) atTop (𝓝 a)) :
    Tendsto (fun n => weight b (u n) (N (u n))) atTop (𝓝 (weight b x a)) := by
  cases b
  · exact (continuous_im.continuousAt.tendsto.comp ((tendsto_const_nhds.sub hu).mul hn)).neg
  · exact (continuous_im.continuousAt.tendsto.comp ((tendsto_const_nhds.add hu).mul hn)).neg

variable (t : Transforms W N) (h : Admissible A m W) (hm : 0 < m) (hma : m ≤ A)

include t h hm hma

private lemma peak_bound (b : Bool) (z : ℂ) (hz : z ∈ U) :
    ‖peak A N b z‖ ≤ Real.exp (48 * A ^ 3 + 2 * A) := by
  rw [peak_norm, Real.exp_le_exp]
  exact (sub_le_self _ ((admissible_chord (hm.trans_le hma)).range z hz b).1).trans
    (t.weight_bound h hm hma hz b)

private lemma boundary_bound (b : Bool) (k : ℕ) (x : ℝ) (u : ℕ → ℂ)
    (hu : ∀ n, u n ∈ U) (hx : Tendsto u atTop (𝓝 (x : ℂ))) (r : ℝ)
    (hr : ∀ n, r ≤ ‖damp (u n) * peak A N b (u n) ^ k‖) : r ≤ 1 := by
  have ha := hm.trans_le hma
  by_cases he : x ^ 2 = 1
  · have hd : ContinuousAt damp (x : ℂ) := by
      unfold damp
      exact (continuousAt_const.sub (continuousAt_id.pow 2)).div
        ((continuousAt_id.add continuousAt_const).pow 3)
        (pow_ne_zero _ (ne_of_apply_ne im (by simp)))
    have hz : damp x = 0 := by simp [damp, ← ofReal_pow, he]
    have hlim := (hd.tendsto.comp hx).norm.mul_const (Real.exp (48 * A ^ 3 + 2 * A) ^ k)
    rw [hz, norm_zero, zero_mul] at hlim
    refine le_trans (ge_of_tendsto hlim (Eventually.of_forall ?_)) zero_le_one
    intro n
    specialize hr n
    rw [norm_mul, norm_pow] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (peak_bound t h hm hma b _ (hu n)) _) (norm_nonneg _))
  obtain ⟨a, _, φ, hφ, hn⟩ := (isCompact_closedBall (0 : ℂ) (16 * A ^ 3)).tendsto_subseq
    (fun n => mem_closedBall_zero_iff.mpr (t.bound h hm hma (hu n)))
  have hx' := hx.comp hφ.tendsto_atTop
  have hl (c) := limit_weight (N := N) c hx' hn
  have hw (c) := ge_of_tendsto (hl c) (Eventually.of_forall fun n =>
    (t.weights h hm (hu (φ n))).1 c)
  have hp := le_of_tendsto ((hl true).mul (hl false)) (Eventually.of_forall fun n =>
    (t.weights h hm (hu (φ n))).2)
  have hr' (n : ℕ) :
      r ≤ Real.exp (weight b (u n) (N (u n)) - weight b (u n) (chord A (u n))) ^ k := by
    specialize hr n
    rw [norm_mul, norm_pow, peak_norm] at hr
    exact hr.trans (mul_le_of_le_one_left (by positivity) (damp_bounds (hu n)).2.1)
  rcases lt_or_gt_of_ne he with hi | ho
  · have ht := limit_weight (N := chord A) b hx'
      ((chord_real_hol A x hi).continuousAt.tendsto.comp hx')
    have he' := ge_of_tendsto (((hl b).sub ht).rexp.pow k)
      (Eventually.of_forall fun n => hr' (φ n))
    exact he'.trans (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (sub_nonpos.mpr ((scalar ha a hw hp b).1 hi))))
  · have ht := (hl b).rexp.pow k
    rw [(scalar ha a hw hp b).2 ho, Real.exp_zero, one_pow] at ht
    refine ge_of_tendsto ht (Eventually.of_forall fun n => (hr' (φ n)).trans ?_)
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
      (sub_le_self _ ((admissible_chord ha).range _ (hu (φ n)) b).1)) _

private lemma compare (b : Bool) {z : ℂ} (hz : z ∈ U) :
    weight b z (N z) ≤ weight b z (chord A z) := by
  have ha := hm.trans_le hma
  have he : DifferentiableOn ℂ (peak A N b) U := by
    have hc := (admissible_chord ha).hol.differentiableOn
    have hn := t.hol.differentiableOn
    have hw : DifferentiableOn ℂ (fun w => if b then 1 + w else 1 - w) U := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    exact ((differentiableOn_const I).mul (hw.mul (hn.sub hc))).cexp
  have hd : DifferentiableOn ℂ damp U := by
    refine (differentiableOn_const 1 |>.sub (differentiableOn_id.pow 2)).div
      ((differentiableOn_id.add_const I).pow 3) ?_
    exact fun w hw => pow_ne_zero _ (ne_of_apply_ne im (ne_of_gt (add_pos hw one_pos)))
  have hle (k : ℕ) : ‖damp z * peak A N b z ^ k‖ ≤ 1 := by
    refine maximum (hd.mul (he.pow k)) (B := Real.exp (48 * A ^ 3 + 2 * A) ^ k) ?_
      (boundary_bound t h hm hma b k) hz
    intro w hw
    change ‖damp w * peak A N b w ^ k‖ * ‖w + I‖ ≤ _
    rw [norm_mul, norm_pow, mul_right_comm]
    exact (mul_le_of_le_one_left (by positivity) (damp_bounds hw).2.2).trans
      (pow_le_pow_left₀ (norm_nonneg _) (peak_bound t h hm hma b w hw) _)
  suffices ‖peak A N b z‖ ≤ 1 by rwa [peak_norm, Real.exp_le_one_iff, sub_nonpos] at this
  by_contra! hgt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖damp z‖) hgt
  specialize hle k
  rw [norm_mul, norm_pow, mul_comm] at hle
  exact hle.not_gt ((div_lt_iff₀ (norm_pos_iff.mpr (damp_bounds hz).1)).mp hk)

/-- The implicit shift of an admissible function with positive mass at most `A` is
admissible with mass decreased by one and with the same reference length. -/
public lemma Transforms.admissible : Admissible A (m - 1) N := by
  exact ⟨t.hol, t.symm, fun _ hz b => ⟨(t.weights h hm hz).1 b, compare t h hm hma b hz⟩,
    t.mass h hm⟩

end

end MathlibExt.Geometry.Equichordal
