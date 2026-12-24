/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AmbidextrousSofa.Profile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
# Contact inequalities through the turn

At angle `t`, the two outer walls are controlled by the support at `t` and at its
complement. For the reentrant corner one of two inequalities suffices. A point on the
central arc switches from one to the other exactly at its own parameter.
-/

open Real Set

namespace MovingSofa.Romik.Parameters

-- Split at the joins rather than assuming the contact velocities agree there.
private lemma compare_ends {f : ℝ → ℝ} (hf : Continuous f) (cuts : List ℝ) {a b : ℝ}
    (hab : a ≤ b) (hd : ∀ t ∈ Ioo a b, t ∉ cuts → ∃ v, HasDerivAt f v t ∧ 0 ≤ v) :
    f a ≤ f b := by
  induction cuts generalizing a b with
  | nil =>
    have hm : MonotoneOn f (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuousOn ?_ ?_ <;>
        rw [interior_Icc] <;> intro t ht
      · obtain ⟨_, h, _⟩ := hd t ht List.not_mem_nil
        exact h.differentiableAt.differentiableWithinAt
      · obtain ⟨_, h, hv⟩ := hd t ht List.not_mem_nil
        rwa [h.deriv]
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | cons c cs ih =>
    by_cases hc : c ∈ Ioo a b
    · refine (ih hc.1.le ?_).trans (ih hc.2.le ?_)
      · exact fun t ht h ↦ hd t ⟨ht.1, ht.2.trans hc.2⟩ (by simp [ht.2.ne, h])
      · exact fun t ht h ↦ hd t ⟨hc.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', h])
    · apply ih hab
      intro t ht h
      have he : t ≠ c := by rintro rfl; contradiction
      exact hd t ht (by simp [he, h])

variable (p : Parameters) {t u : ℝ}

private lemma peak {f : ℝ → ℝ} (hf : Continuous f) (ht : t ∈ Icc 0 (π / 2))
    (hu : u ∈ Icc 0 (π / 2))
    (hd : ∀ v k, p.Tangents v k → k ∈ Icc (0 : ℝ) 1 →
      ∃ w, 0 ≤ w ∧ HasDerivAt f (w * sin (t - v)) v) : f u ≤ f t := by
  have step (v : ℝ) (h : v ∉ [p.β, p.b]) :
      ∃ w, 0 ≤ w ∧ HasDerivAt f (w * sin (t - v)) v := by
    have hβ : v ≠ p.β := fun e ↦ h (by simp [e])
    have hb : v ≠ p.b := fun e ↦ h (by simp [e])
    rcases hβ.lt_or_gt with h' | h'
    · exact hd _ _ (p.tangent_left h') ⟨le_rfl, zero_le_one⟩
    · obtain ⟨k, hk, hk'⟩ := p.speeds h' hb
      exact hd _ _ hk' (Ioo_subset_Icc_self hk)
  rcases le_total u t with h | h
  · apply compare_ends hf [p.β, p.b] h
    intro v hv hv'
    obtain ⟨w, hw, hdw⟩ := step v hv'
    exact ⟨_, hdw, mul_nonneg hw (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hv.2.le)
      (by linarith [hu.1, ht.2, hv.1, pi_pos]))⟩
  · apply neg_le_neg_iff.mp
    apply compare_ends (f := fun x ↦ -f x) hf.neg [p.β, p.b] h
    intro v hv hv'
    obtain ⟨w, hw, hdw⟩ := step v hv'
    exact ⟨_, hdw.fun_neg, neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hw
      (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hv.1.le)
        (by linarith [ht.1, hu.2, hv.2, pi_pos])))⟩

private lemma outer_contact (ht : t ∈ Icc 0 (π / 2)) (hu : u ∈ Icc 0 (π / 2)) :
    cos t * p.X u + sin t * p.Y u ≤ p.H t := by
  obtain ⟨cx, cy⟩ := p.continuous_outer
  apply p.peak (f := fun v ↦ cos t * p.X v + sin t * p.Y v) (by fun_prop) ht hu
  rintro v k ⟨hx, hy, _⟩ hk
  refine ⟨k, hk.1, ?_⟩
  convert (hx.const_mul (cos t)).fun_add (hy.const_mul (sin t)) using 1
  rw [sin_sub]; ring

private lemma inner_eq (t : ℝ) : cos t * p.U t - sin t * p.V t = p.H t - 1 := by
  unfold H U V
  linear_combination -sin_sq_add_cos_sq t

private lemma inner_contact (ht : t ∈ Icc 0 (π / 2)) (hu : u ∈ Icc 0 (π / 2)) :
    p.H t - 1 ≤ cos t * p.U u - sin t * p.V u := by
  have cu : Continuous p.U := p.continuous_outer.1.sub continuous_cos
  have cv : Continuous p.V := continuous_sin.sub p.continuous_outer.2
  rw [← p.inner_eq]
  apply neg_le_neg_iff.mp
  apply p.peak (f := fun v ↦ -(cos t * p.U v - sin t * p.V v)) (by fun_prop) ht hu
  rintro v k ⟨_, _, hx, hy⟩ hk
  refine ⟨1 - k, sub_nonneg.mpr hk.2, ?_⟩
  convert ((hx.const_mul (cos t)).fun_sub (hy.const_mul (sin t))).fun_neg using 1
  rw [sin_sub]; ring

-- Slide left along the line of inner contact at u. The new point still clears the
-- vertical wall at every later angle. No quotient by a vanishing sine is needed.
private lemma after_contact {x y : ℝ} (hu : 0 < u) (hut : u ≤ t) (ht : t ≤ π / 2)
    (hx : x ≤ p.U u) (he : cos u * x - sin u * y = p.H u - 1) :
    p.H t - 1 ≤ cos t * x - sin t * y := by
  apply (p.inner_contact ⟨hu.le.trans hut, ht⟩ ⟨hu.le, hut.trans ht⟩).trans
  apply (mul_le_mul_iff_right₀ (sin_pos_of_pos_of_lt_pi hu (by linarith [pi_pos]))).mp
  have h := mul_nonneg (sub_nonneg.mpr hx) (sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr hut) (by linarith [pi_pos]))
  rw [sin_sub] at h
  linear_combination h - sin t * he + sin t * p.inner_eq u

private lemma central_contact (ht : t ∈ Icc 0 (π / 2)) (hu : u ∈ Icc p.β (π / 4)) :
    p.H t - 1 ≤ cos t * p.P u - sin t * p.Q u ∨
    p.H (π / 2 - t) - 1 ≤ sin t * (-p.P u) - cos t * p.Q u := by
  have hv : π / 2 - u ∈ Icc p.β p.b := by
    unfold b
    constructor <;> linarith [p.β_lt, hu.1, hu.2]
  have hp : p.P u ∈ Icc 0 (p.U p.β) := p.ranges.1 ▸ mem_image_of_mem _ hu
  have hβ : p.β ≤ π / 2 := by linarith [p.β_lt, pi_pos]
  have hU (v : ℝ) (h : v ∈ Icc p.β (π / 2)) : p.U p.β ≤ p.U v :=
    p.contact_order.2.1.monotoneOn (left_mem_Icc.mpr hβ) h h.1
  rcases le_total u t with h | h
  · left
    refine p.after_contact (p.β_pos.trans_le hu.1) h ht.2
      (hp.2.trans (hU u ⟨hu.1, h.trans ht.2⟩)) ?_
    rw [p.H_middle ⟨hu.1, by unfold b; linarith [p.β_lt, hu.2]⟩]
    unfold P Q
    linear_combination (p.M u - 1) * sin_sq_add_cos_sq u
  · right
    have h₁ : 0 < π / 2 - u := p.β_pos.trans_le hv.1
    have h₂ : π / 2 - u ≤ π / 2 := by linarith [ht.1]
    have hh := p.after_contact (x := -p.P u) (y := p.Q u) h₁
      (show π / 2 - u ≤ π / 2 - t by linarith) (by linarith [ht.1])
      ((neg_nonpos.mpr hp.1).trans (hp.1.trans (hp.2.trans (hU _ ⟨hv.1, h₂⟩))))
    rw [cos_pi_div_two_sub, sin_pi_div_two_sub, cos_pi_div_two_sub, sin_pi_div_two_sub,
      p.H_middle hv, (p.reflect u).1] at hh
    apply hh
    unfold P Q
    linear_combination (p.N u - 1) * sin_sq_add_cos_sq u

/-- The outer wall bound and the alternative clearances at the inner corner for a point
on the upper boundary of the first quadrant, for every angle in the turn. -/
public lemma clear {h : ℝ → ℝ} (hh : p.Profile h) {x : ℝ} (hx : x ∈ Icc 0 p.a)
    (ht : t ∈ Icc 0 (π / 2)) :
    cos t * x + sin t * h x ≤ p.H t ∧
      (p.H t - 1 ≤ cos t * x - sin t * h x ∨
        p.H (π / 2 - t) - 1 ≤ sin t * (-x) - cos t * h x) := by
  have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
  have hr : π / 2 ∈ Icc (0 : ℝ) (π / 2) := ⟨by positivity, le_rfl⟩
  have hy := mul_le_mul_of_nonneg_left (p.height hh hx).2 hs
  constructor
  · rcases le_total x (p.a / 2) with k | k
    · apply le_trans _ (p.outer_contact ht hr)
      rw [p.top.1, p.top.2.1]
      exact add_le_add (mul_le_mul_of_nonneg_left k hc) hy
    · have hx' : x ∈ p.X '' Icc p.β (π / 2) := by rw [p.ranges.2.2]; exact ⟨k, hx.2⟩
      obtain ⟨v, hv, rfl⟩ := hx'
      rw [hh.outer v hv]
      exact p.outer_contact ht ⟨p.β_pos.le.trans hv.1, hv.2⟩
  · rcases p.cover hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [hh.corner v hv]
      exact p.central_contact ht hv
    · left
      rw [hh.inner v hv]
      exact p.inner_contact ht ⟨p.β_pos.le.trans hv.1, hv.2⟩
    · left
      have k : p.X v ∈ Icc (p.a / 2) p.a := p.ranges.2.2 ▸ mem_image_of_mem _ hv
      apply (p.inner_contact ht hr).trans
      rw [p.top.2.2.1, p.top.2.2.2]
      exact sub_le_sub (mul_le_mul_of_nonneg_left k.1 hc) hy

end MovingSofa.Romik.Parameters
