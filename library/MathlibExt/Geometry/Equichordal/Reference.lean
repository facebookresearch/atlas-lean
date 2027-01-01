/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Equichordal.HalfPlane
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
# Analytic chord length and admissible profiles

On the upper half-plane, the two weighted values `(1 ± z) * chord A z` multiply to `-A²`.
The product of their negative imaginary parts is at most `A²` for every real `A`.
-/

open Complex Filter Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate

namespace MathlibExt.Geometry.Equichordal

@[expose] public noncomputable section

local notation "U" => upperHalfPlaneSet

/-- The reference function `-i A / √(1-z²)` for real `A` and complex `z`, with principal
square root and division by zero interpreted as zero. -/
def chord (A : ℝ) (z : ℂ) : ℂ := -(I * (A / (1 - z ^ 2) ^ (2⁻¹ : ℂ)))

/-- The negative imaginary part of `(1+z)a` for `true`, or of `(1-z)a` for `false`. -/
def weight (b : Bool) (z a : ℂ) : ℝ := -(((if b then 1 + z else 1 - z) * a).im)

/-- `G` is analytic on the upper half-plane, commutes there with reflection across the
imaginary axis, and has both weighted heights between zero and those of `chord A` there.
Its axis mass is `m`, meaning `p (-Im G(ip)) → m` as `p → +∞`. -/
structure Admissible (A m : ℝ) (G : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ G U
  symm : ∀ z ∈ U, G (-conj z) = -conj (G z)
  range : ∀ z ∈ U, ∀ b, weight b z (G z) ∈ Icc 0 (weight b z (chord A z))
  mass : Tendsto (fun p : ℝ => p * -(G (I * p)).im) atTop (𝓝 m)

variable {A m : ℝ} {z : ℂ} {G : ℂ → ℂ}

/-- The two weights sum to twice the unweighted height. -/
lemma weight_add (z a : ℂ) : weight true z a + weight false z a = 2 * -a.im := by
  simp [weight, add_mul, sub_mul]
  ring

private lemma slit (hz : z ∈ U) : 1 - z ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  simp only [pow_two, sub_re, sub_im, one_re, one_im, mul_re, mul_im]
  by_cases hx : z.re = 0
  · left
    rw [hx]
    nlinarith [sq_nonneg z.im]
  · right
    have h : z.re * z.im ≠ 0 := mul_ne_zero hx (ne_of_gt hz)
    intro he
    apply h
    linarith

private lemma chord_hol (A : ℝ) (hz : 1 - z ^ 2 ∈ slitPlane) : AnalyticAt ℂ (chord A) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => (1 - w ^ 2) ^ (2⁻¹ : ℂ)) z :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hz).comp_of_eq
      (show AnalyticAt ℂ (fun w : ℂ => 1 - w ^ 2) z from
        analyticAt_const.sub (analyticAt_id.pow 2)) rfl
  exact (analyticAt_const.mul (analyticAt_const.div h
    (cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero hz))))).neg

/-- The reference function is analytic at every real point strictly between `-1` and `1`. -/
lemma chord_real_hol (A x : ℝ) (hx : x ^ 2 < 1) : AnalyticAt ℂ (chord A) x := by
  apply chord_hol
  rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub]
  exact mem_slitPlane_iff.mpr (.inl (sub_pos.mpr hx))

private lemma chord_ofReal (A t : ℝ) (ht : 0 < t) (he : 1 - z ^ 2 = ↑t) :
    chord A z = -(I * ↑(A / √t)) := by
  rw [chord, he, ofReal_div, Real.sqrt_eq_rpow, ofReal_cpow ht.le]
  norm_num

/-- For every real `A` and real `|x| < 1`, `Im(chord A x) = -A / √(1-x²)`. -/
lemma chord_real (A x : ℝ) (hx : x ^ 2 < 1) : (chord A x).im = -(A / √(1 - x ^ 2)) := by
  rw [chord_ofReal A _ (sub_pos.mpr hx) (by push_cast; rfl)]
  simp

/-- For all real `A,p`, the value of `chord A` at `ip` is `-i A / √(1+p²)`. -/
lemma chord_axis (A p : ℝ) : chord A (I * p) = -(I * ↑(A / √(1 + p ^ 2))) := by
  apply chord_ofReal A _ (by positivity)
  rw [mul_pow, I_sq]
  push_cast
  ring

/-- On the upper half-plane, the two weighted reference values multiply to `-A²`. -/
lemma chord_product (A : ℝ) (hz : z ∈ U) :
    ((1 + z) * chord A z) * ((1 - z) * chord A z) = -(A : ℂ) ^ 2 := by
  rw [mul_mul_mul_comm, ← sq, ← sq_sub_sq, one_pow, chord, neg_sq, mul_pow, I_sq,
    div_pow, cpow_ofNat_inv_pow]
  have hn := slitPlane_ne_zero (slit hz)
  field_simp

private lemma weight_ne (ha : 0 < A) (hz : z ∈ U) (b : Bool) :
    weight b z (chord A z) ≠ 0 := by
  let u := (1 + z) * chord A z
  let v := (1 - z) * chord A z
  have e : u * v = -(A : ℂ) ^ 2 := chord_product A hz
  have en : u * v ≠ 0 := e ▸ neg_ne_zero.mpr (pow_ne_zero _ (ofReal_ne_zero.mpr ha.ne'))
  have hi := congrArg im e
  rw [mul_im, ← ofReal_pow, neg_im, ofReal_im, neg_zero] at hi
  intro h0
  have huv : u.im = 0 ∧ v.im = 0 := by
    cases b
    · have hv : v.im = 0 := neg_eq_zero.mp h0
      rw [hv, mul_zero, zero_add] at hi
      refine ⟨(mul_eq_zero.mp hi).resolve_right (fun hr => en ?_), hv⟩
      rw [show v = 0 from Complex.ext hr hv, mul_zero]
    · have hu : u.im = 0 := neg_eq_zero.mp h0
      rw [hu, zero_mul, add_zero] at hi
      refine ⟨hu, (mul_eq_zero.mp hi).resolve_left (fun hr => en ?_)⟩
      rw [show u = 0 from Complex.ext hr hu, zero_mul]
  simp only [u, v, add_mul, sub_mul, one_mul, add_im, sub_im, mul_im] at huv
  have him : (chord A z).im = 0 := by linarith
  have hre : (chord A z).re = 0 := by
    apply (mul_eq_zero.mp (show z.im * (chord A z).re = 0 from ?_)).resolve_left (ne_of_gt hz)
    rw [him] at huv
    linarith
  apply en
  simp [u, v, show chord A z = 0 from Complex.ext hre him]

private lemma weight_pos (ha : 0 < A) (hz : z ∈ U) (b : Bool) :
    0 < weight b z (chord A z) := by
  let f (w : ℂ) := weight b w (chord A w)
  have hi : 0 < f I := by
    have e : chord A I = -(I * ↑(A / √(1 + (1 : ℝ) ^ 2))) := by simpa using chord_axis A 1
    have hpos : 0 < A / √(1 + (1 : ℝ) ^ 2) := by positivity
    cases b <;> simpa [f, weight, e, mul_im, mul_re] using hpos
  have hc : ContinuousOn f U := by
    have hc' : ContinuousOn (chord A) U := fun w hw =>
      (chord_hol A (slit hw)).continuousAt.continuousWithinAt
    cases b <;> simp only [f, weight, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  by_contra! hn
  obtain ⟨w, hw, he⟩ := (convex_halfSpace_im_gt 0).isPreconnected.intermediate_value hz
    (by simp : I ∈ U) hc (show 0 ∈ Icc (f z) (f I) from ⟨hn, hi.le⟩)
  exact weight_ne ha hw b he

/-- The weighted reference heights have product at most `A²` on the upper half-plane. -/
lemma chord_weight_le (A : ℝ) (hz : z ∈ U) :
    weight true z (chord A z) * weight false z (chord A z) ≤ A ^ 2 := by
  simp only [weight, Bool.false_eq_true, ↓reduceIte, neg_mul_neg]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul (abs_im_le_norm _) (abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _)).trans ?_
  rw [← norm_mul, chord_product A hz, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]

private lemma chord_mass (A : ℝ) : Tendsto (fun p : ℝ => p * -(chord A (I * p)).im)
    atTop (𝓝 A) := by
  have h : Tendsto (fun p : ℝ => A / √(p⁻¹ ^ 2 + 1)) atTop (𝓝 A) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := A)).div
      ((((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const 1).sqrt) (by norm_num)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [chord_axis, neg_im, I_mul_im, ofReal_re, neg_neg,
    show p⁻¹ ^ 2 + 1 = (1 + p ^ 2) / p ^ 2 by field_simp]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hp.le, div_div_eq_mul_div]
  ring

/-- Positive reference mass yields an admissible profile with its own length as upper bound. -/
lemma admissible_chord (ha : 0 < A) : Admissible A A (chord A) := by
  refine ⟨fun z hz => chord_hol A (slit hz), ?_, fun z hz b =>
    ⟨(weight_pos ha hz b).le, le_rfl⟩, chord_mass A⟩
  intro z hz
  rw [chord, chord, neg_sq, ← map_pow, ← map_one (conj : ℂ →+* ℂ), ← map_sub,
    conj_cpow _ _ (slitPlane_arg_ne_pi (slit hz))]
  simp [map_ofNat]

/-- For `A > 0`, if `G` is admissible under `chord A` with mass `m`, then `chord A - G`
is admissible under the same reference with mass `A - m`. -/
lemma Admissible.complement (h : Admissible A m G) (ha : 0 < A) :
    Admissible A (A - m) (fun z => chord A z - G z) := by
  have c := admissible_chord ha
  refine ⟨fun z hz => (c.hol z hz).sub (h.hol z hz), ?_, ?_, ?_⟩
  · intro z hz
    rw [h.symm z hz, c.symm z hz, map_sub]
    ring
  · intro z hz b
    obtain ⟨hl, hu⟩ := h.range z hz b
    simp only [mem_Icc, weight, mul_sub, sub_im] at hl hu ⊢
    constructor <;> linarith
  · exact (c.mass.sub h.mass).congr' (Eventually.of_forall fun p => by simp only [sub_im]; ring)

/-- A reference profile of positive mass at most `A` is admissible under `chord A`. -/
lemma admissible_seed (hm : 0 < m) (hle : m ≤ A) : Admissible A m (chord m) := by
  have c := admissible_chord hm
  refine ⟨c.hol, c.symm, fun z hz b => ⟨(c.range z hz b).1, ?_⟩, c.mass⟩
  rcases hle.eq_or_lt with he | ht
  · rw [he]
  have h := weight_pos (sub_pos.mpr ht) hz b
  rw [show chord (A - m) z = chord A z - chord m z by simp only [chord, ofReal_sub]; ring] at h
  simp only [weight, mul_sub, sub_im] at h ⊢
  linarith

/-- A positive-mass admissible function maps the upper half-plane into the lower half-plane. -/
lemma Admissible.low (h : Admissible A m G) (hm : 0 < m) (hz : z ∈ U) : (G z).im < 0 := by
  let E (w : ℂ) := Complex.exp (-(I * G w))
  have he (w) : ‖E w‖ = Real.exp (G w).im := by simp [E, norm_exp]
  have hle (w) (hw : w ∈ U) : (G w).im ≤ 0 := by
    linarith [(h.range w hw true).1, (h.range w hw false).1, weight_add w (G w)]
  refine (hle z hz).lt_of_ne fun e => ?_
  have hd : DifferentiableOn ℂ E U := fun w hw =>
    (((differentiableAt_const _).mul (h.hol w hw).differentiableAt).neg.cexp).differentiableWithinAt
  have hmax : IsMaxOn (norm ∘ E) U z := by
    intro w hw
    change ‖E w‖ ≤ ‖E z‖
    rw [he, he, e, Real.exp_le_exp]
    exact hle w hw
  obtain ⟨p, hp, hp'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.mass.eventually (lt_mem_nhds hm))).exists
  have hu : I * p ∈ U := by simpa [upperHalfPlaneSet] using hp
  have eq : ‖E (I * p)‖ = ‖E z‖ := norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet hd hz hmax hu
  rw [he, he, e, Real.exp_eq_exp] at eq
  simp [eq] at hp'

/-- On the positive imaginary axis, admissibility forces the real part to vanish. -/
lemma Admissible.axis (h : Admissible A m G) {p : ℝ} (hp : 0 < p) :
    G (I * p) = -(I * ↑(-(G (I * p)).im)) := by
  have e := congrArg re (h.symm (I * p) (by simpa [upperHalfPlaneSet] using hp))
  simp at e
  apply Complex.ext <;> simp
  linarith

end

end MathlibExt.Geometry.Equichordal
