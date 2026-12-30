/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Equichordal.ImplicitShift
import Mathlib.Tactic

/-!
# Uniform bounds after the implicit shift

For a small fixed vertical displacement, Schwarz–Pick compares a shifted value to one in a
strip where the mass controls its norm. The imaginary part of the reciprocal displacement
absorbs the small denominator at the starting point. The two weights are transported
exactly, but their upper bounds are initially known only at the displaced point.
-/

open Complex Filter Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace MathlibExt.Geometry.Equichordal

noncomputable section

local notation "U" => upperHalfPlaneSet

variable {A m : ℝ} {z w : ℂ} {W N : ℂ → ℂ}

/-- For any two upper-half-plane points `z,w`, an admissible `W` of positive mass satisfies
`‖W z - W w‖² Im z Im w ≤ ‖z - w‖² (-Im(W z)) (-Im(W w))`, by `halfPlane_pick` for `-W`. -/
public lemma Admissible.pick (h : Admissible A m W) (hm : 0 < m) (hz : z ∈ U) (hw : w ∈ U) :
    ‖W z - W w‖ ^ 2 * (z.im * w.im) ≤ ‖z - w‖ ^ 2 * (-(W z).im * -(W w).im) := by
  have hn : MapsTo (fun v => -W v) U U := fun v hv => neg_pos.mpr (h.low hm hv)
  have hp := halfPlane_pick h.hol.differentiableOn.neg hn hz hw
  simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev (W w), neg_im] using hp

/-- The scaled axis height of an admissible function of positive mass is nondecreasing
on the positive axis. -/
public lemma Admissible.monotone (h : Admissible A m W) (hm : 0 < m) :
    MonotoneOn (fun p => p * height W p) (Ioi 0) := by
  intro x hx y hy hxy
  have hu : I * x ∈ U := by simpa [upperHalfPlaneSet] using hx
  have hv : I * y ∈ U := by simpa [upperHalfPlaneSet] using hy
  let u := height W x
  let v := height W y
  have h₁ : 0 < u := neg_pos.mpr (h.low hm hu)
  have h₂ : 0 < v := neg_pos.mpr (h.low hm hv)
  have hp : (v-u)^2 * (x*y) ≤ (y-x)^2 * (u*v) := by
    have he := h.pick hm hu hv
    have e : W (I * x) - W (I * y) = I * ↑(v-u) := by
      rw [h.axis hx, h.axis hy, ofReal_sub, mul_sub, neg_sub_neg]
      rfl
    rw [e, ← mul_sub I, ← ofReal_sub, norm_mul, norm_mul, norm_I, one_mul, one_mul,
      norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, I_mul_im,
      I_mul_im, ofReal_re, ofReal_re, sub_sq_comm x y] at he
    exact he
  change x * u ≤ y * v
  by_contra! e
  have hl : v < u := by
    apply lt_of_mul_lt_mul_left _ (le_of_lt hx)
    nlinarith [mul_le_mul_of_nonneg_right hxy h₂.le]
  have hh := mul_pos (sub_pos.mpr e) (sub_pos.mpr
    (show x * v < y * u by
      nlinarith [mul_le_mul_of_nonneg_right hxy h₁.le, mul_lt_mul_of_pos_left hl hx]))
  nlinarith only [hp, hh]

private lemma mass_bound (h : Admissible A m W) (hm : 0 < m) (hz : z ∈ U) :
    ‖W z‖ ≤ m / z.im := by
  have hz' : 0 < z.im := hz
  have hw : Tendsto (fun p : ℝ => W (I * p)) atTop (𝓝 0) := by
    have ht : Tendsto (fun p : ℝ => height W p) atTop (𝓝 0) := by
      refine (h.mass.div_atTop tendsto_id).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      exact mul_div_cancel_left₀ _ hp.ne'
    have hi := (ht.ofReal.const_mul I).neg
    simp only [ofReal_zero, mul_zero, neg_zero] at hi
    exact hi.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun p hp => (h.axis hp).symm)
  have ht : Tendsto (fun p : ℝ => ‖z - I * p‖ / p) atTop (𝓝 1) := by
    have ho := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.mul_const z).sub_const I).norm
    simp only [ofReal_zero, zero_mul, zero_sub, norm_neg, norm_I] at ho
    refine ho.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have e : ↑p⁻¹ * z - I = (z - I * p) / ↑p := by
      have hn := ofReal_ne_zero.mpr hp.ne'
      push_cast
      field_simp
    simp only [e, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hle : ‖W z‖ ^ 2 * z.im ≤ m * -(W z).im := by
    have h₁ := ((tendsto_const_nhds (x := W z)).sub hw).norm.pow 2 |>.mul_const z.im
    have h₂ := ((ht.pow 2).mul h.mass).mul_const (-(W z).im)
    rw [sub_zero] at h₁
    rw [one_pow, one_mul] at h₂
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have he := h.pick hm hz (show I * p ∈ U by simpa [upperHalfPlaneSet] using hp)
    rw [I_mul_im, ofReal_re] at he
    change ‖W z - W (I * p)‖ ^ 2 * z.im ≤ (‖z - I * p‖ / p) ^ 2 *
      (p * -(W (I * p)).im) * -(W z).im
    field_simp
    linarith only [he]
  have hne : W z ≠ 0 := fun he => (h.low hm hz).ne (congrArg im he)
  apply (le_div_iff₀ hz').mpr
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hne)
  linarith only [hle, mul_le_mul_of_nonneg_left
    ((neg_le_abs (W z).im).trans (abs_im_le_norm _)) hm.le]

private lemma strip (ha : 0 < A) (hz : z ∈ U) : ‖chord A z‖ ≤ A / √(2 * z.im) := by
  have hy : 0 < z.im := hz
  have h : 2 * z.im ≤ ‖1 - z ^ 2‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [Complex.sq_norm, normSq_apply]
    simp only [pow_two, sub_re, one_re, mul_re, sub_im, one_im, mul_im]
    linarith only [sq_nonneg (z.re ^ 2 + z.im ^ 2 - 1)]
  rw [chord, norm_neg, norm_mul, norm_I, one_mul, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_pos ha]
  apply div_le_div_of_nonneg_left ha.le (by positivity)
  rw [Real.sqrt_le_iff, ← norm_pow, cpow_ofNat_inv_pow]
  exact ⟨norm_nonneg _, h⟩

private lemma small_step {η v q b c d : ℝ} (hη : 0 < η) (hv : 0 < v)
    (hc : 0 ≤ c) (href : 4 * η * c ≤ 1)
    (hcmp : d ^ 2 * (v * (v + η)) ≤ η ^ 2 * (b * c)) (hsub : b ≤ v * q ^ 2) :
    d ^ 2 ≤ q ^ 2 / 4 := by
  apply le_of_mul_le_mul_right _ (mul_pos hv hη)
  have le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub hc) (sq_nonneg η)
  have le' := mul_le_mul_of_nonneg_left href (show 0 ≤ q ^ 2 * v * η by positivity)
  linarith only [hcmp, le, le', mul_nonneg (sq_nonneg d) (sq_nonneg v)]

/-- A shift of an admissible function of positive mass at most the positive reference
length `A` is bounded by `16 A³` throughout the upper half-plane. -/
public lemma Transforms.bound (t : Transforms W N) (h : Admissible A m W) (hm : 0 < m)
    (hma : m ≤ A) (hz : z ∈ U) : ‖N z‖ ≤ 16 * A ^ 3 := by
  let w := z + (N z)⁻¹
  let η := 1 / (8 * A ^ 2)
  let ξ := w + I * η
  have ha := hm.trans_le hma
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨hw, he⟩ := t.rel z hz
  have hv : 0 < w.im := hw
  have hξ : ξ.im = w.im + η := by simp [ξ]
  have hx : ξ ∈ U := show 0 < ξ.im by rw [hξ]; positivity
  have hc : 4 * η * -(W ξ).im ≤ 1 := by
    have hs : -(W ξ).im ≤ -(chord A ξ).im := by
      linarith only [(h.range ξ hx true).2, (h.range ξ hx false).2,
        weight_add ξ (W ξ), weight_add ξ (chord A ξ)]
    have hle := hs.trans (((neg_le_abs _).trans (abs_im_le_norm _)).trans (strip ha hx))
    have hi : η ≤ ξ.im := by rw [hξ]; linarith
    have hb := hle.trans (div_le_div_of_nonneg_left ha.le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 2 by norm_num))))
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * η)).trans ?_
    rw [← mul_div_assoc, div_le_one (by positivity), Real.le_sqrt (by positivity) (by positivity)]
    unfold η
    field_simp
    norm_num
  have hp := h.pick hm hw hx
  have hd : ‖w - ξ‖ = η := by simp [ξ, abs_of_pos hη]
  change ‖W w - W ξ‖ ^ 2 * (w.im * ξ.im) ≤ ‖w - ξ‖ ^ 2 * (-(W w).im * -(W ξ).im) at hp
  rw [hd, hξ, show W w = N z from he] at hp
  have hn : (N z).im < 0 := he ▸ h.low hm hw
  have hb : -(N z).im ≤ w.im * ‖N z‖ ^ 2 := by
    have he' : ((N z)⁻¹).im ≤ w.im := le_add_of_nonneg_left (le_of_lt hz)
    rw [inv_im, normSq_eq_norm_sq] at he'
    exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (fun e => hn.ne (congrArg im e))))).mp he'
  have hsmall := small_step hη hv (neg_pos.mpr (h.low hm hx)).le hc hp hb
  have hhalf : ‖N z - W ξ‖ ≤ ‖N z‖ / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [div_pow]
    norm_num
    exact hsmall
  have hm' : ‖W ξ‖ ≤ A / η := (mass_bound h hm hx).trans
    ((div_le_div_of_nonneg_left hm.le hη (show η ≤ ξ.im by rw [hξ]; linarith)).trans
      (div_le_div_of_nonneg_right hma hη.le))
  have e : A / η = 8 * A ^ 3 := by unfold η; field_simp
  linarith only [hhalf, hm', e, norm_le_norm_sub_add (N z) (W ξ)]

private lemma transport_weight (t : Transforms W N) (h : Admissible A m W) (hm : 0 < m)
    (hz : z ∈ U) (b : Bool) : weight b z (N z) = weight b (z + (N z)⁻¹) (N z) := by
  obtain ⟨hw, he⟩ := t.rel z hz
  have hl := h.low hm hw
  rw [he] at hl
  have hn : N z ≠ 0 := fun e => hl.ne (congrArg im e)
  cases b <;> simp [weight, add_mul, sub_mul, inv_mul_cancel₀ hn]

/-- The shifted weights are nonnegative and their product is at most `A²` for every
admissible input of positive mass and every upper-half-plane argument. -/
public lemma Transforms.weights (t : Transforms W N) (h : Admissible A m W) (hm : 0 < m)
    (hz : z ∈ U) : (∀ b, 0 ≤ weight b z (N z)) ∧
      weight true z (N z) * weight false z (N z) ≤ A ^ 2 := by
  obtain ⟨hw, he⟩ := t.rel z hz
  have hh (b) : weight b z (N z) ∈ Icc 0 (weight b (z + (N z)⁻¹)
      (chord A (z + (N z)⁻¹))) := by
    rw [transport_weight t h hm hz b]
    simpa only [he] using h.range _ hw b
  exact ⟨fun b => (hh b).1, (mul_le_mul (hh true).2 (hh false).2 (hh false).1
    ((hh true).1.trans (hh true).2)).trans (chord_weight_le A hw)⟩

private lemma far (ha : 0 < A) (hw : w ∈ U) (hw' : 2 < ‖w‖) (b : Bool) :
    weight b w (chord A w) ≤ 2 * A := by
  have prod := congrArg norm (chord_product A hw)
  simp only [norm_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, sq_abs] at prod
  have h₁ : ‖1 + w‖ ≤ 1 + ‖w‖ := by simpa using norm_add_le (1 : ℂ) w
  have h₂ : ‖1 - w‖ ≤ 1 + ‖w‖ := by simpa using norm_sub_le (1 : ℂ) w
  have l₁ : ‖w‖ - 1 ≤ ‖1 + w‖ := by
    simpa [sub_neg_eq_add, add_comm] using norm_sub_norm_le w (-1)
  have l₂ : ‖w‖ - 1 ≤ ‖1 - w‖ := by simpa [norm_sub_rev w] using norm_sub_norm_le w 1
  refine ((neg_le_abs _).trans (abs_im_le_norm _)).trans ?_
  rw [norm_mul]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have hplus := mul_le_mul_of_nonneg_right (show ‖1 + w‖ ≤ 4 * ‖1 - w‖ by linarith)
    (mul_nonneg (norm_nonneg (1+w)) (sq_nonneg ‖chord A w‖))
  have hminus := mul_le_mul_of_nonneg_right (show ‖1 - w‖ ≤ 4 * ‖1 + w‖ by linarith)
    (mul_nonneg (norm_nonneg (1-w)) (sq_nonneg ‖chord A w‖))
  split <;> linarith only [prod, hplus, hminus]

/-- Both weights of a shift of an admissible input of positive mass at most `A` are
bounded uniformly on the upper half-plane by `48 A³ + 2 A`. -/
public lemma Transforms.weight_bound (t : Transforms W N) (h : Admissible A m W)
    (hm : 0 < m) (hma : m ≤ A) (hz : z ∈ U) (b : Bool) :
    weight b z (N z) ≤ 48 * A ^ 3 + 2 * A := by
  let w := z + (N z)⁻¹
  have ha := hm.trans_le hma
  rw [transport_weight t h hm hz]
  obtain ⟨hw, he⟩ := t.rel z hz
  rcases le_or_gt ‖w‖ 2 with hs | hs
  · have hh : ‖if b then 1 + w else 1 - w‖ ≤ 3 := by
      have hle : ‖(1 : ℂ)‖ + ‖w‖ ≤ 3 := by rw [norm_one]; linarith
      split
      · exact (norm_add_le (1 : ℂ) w).trans hle
      · exact (norm_sub_le (1 : ℂ) w).trans hle
    unfold weight
    refine ((neg_le_abs _).trans (abs_im_le_norm _)).trans ?_
    rw [norm_mul]
    exact (mul_le_mul hh (t.bound h hm hma hz) (norm_nonneg _) (by norm_num)).trans (by linarith)
  · have hu := (h.range _ hw b).2
    rw [he] at hu
    exact (hu.trans (far ha hw hs b)).trans (le_add_of_nonneg_left (by positivity))

end

end MathlibExt.Geometry.Equichordal
