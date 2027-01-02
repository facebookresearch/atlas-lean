/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.RegularCurve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deforming the boundary curve through injections

In a Cayley coordinate on the source circle, dilate away from the point at infinity. On
the target plane, invert at the marked point, rescale, and invert back with a vertical
shift. The shift prevents poles because the marked point is on a horizontal support line.
Writing the result with a continuous inverse secant quotient makes the limit at scale zero
explicit, including at the exceptional parameter of the Cayley chart.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Curve

open Complex Filter Topology Set

variable (C : Curve)

private def coSlope (w : Circle) : ℂ :=
  if (w : ℂ) = 1 then -I / (C.speed : ℂ) else ((w : ℂ) - 1) / C.point w

private lemma coSlope_mul (w : Circle) : C.coSlope w * C.point w = (w : ℂ) - 1 := by
  by_cases h : w = 1
  · subst w; simp [C.start]
  · have hz : C.point w ≠ 0 := fun e ↦ h (C.inj (e.trans C.start.symm))
    have hw : (w : ℂ) ≠ 1 := fun e ↦ h (Circle.ext e)
    rw [coSlope, ite_eq_right hw, div_mul_cancel₀ _ hz]

private lemma coSlope_cont : Continuous C.coSlope := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases h : w = 1
  · subst w
    let f := fun t : ℝ ↦ (Circle.exp t : ℂ)
    let g := C.point ∘ Circle.exp
    have hf : HasDerivAt f I 0 := by simpa [f] using circle_derivative 0
    have hg : HasDerivAt g (-(C.speed : ℂ)) 0 := by
      rw [← C.tangent]
      exact (C.smooth.differentiable one_ne_zero 0).hasDerivAt
    have hs : ContinuousAt (fun t ↦ dslope f 0 t / dslope g 0 t) 0 := by
      refine (continuousAt_dslope_same.mpr hf.differentiableAt).div
        (continuousAt_dslope_same.mpr hg.differentiableAt) ?_
      rw [dslope_same, hg.deriv]
      exact neg_ne_zero.mpr (ofReal_ne_zero.mpr C.pos.ne')
    have ha : ContinuousAt (fun z : Circle ↦ arg (z : ℂ)) 1 :=
      (Complex.continuousAt_arg (by simp)).comp
        continuous_subtype_val.continuousAt
    have he : ∀ z : Circle, dslope f 0 (arg z) / dslope g 0 (arg z) = C.coSlope z := by
      intro z
      by_cases hz : z = 1
      · subst z
        simp only [Circle.coe_one, arg_one, dslope_same, hf.deriv, hg.deriv, coSlope,
          ite_true, div_neg, neg_div]
      · have hu : (z : ℂ).arg ≠ 0 := fun e ↦ hz (by
          rw [← Circle.exp_arg z, e, Circle.exp_zero])
        have ht : ((z : ℂ).arg : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
        simp only [dslope_of_ne _ hu, slope_def_module, sub_zero, Complex.real_smul,
          ofReal_inv, f, g, Function.comp_apply, Circle.exp_arg, Circle.exp_zero, Circle.coe_one,
          C.start, coSlope, ite_eq_right (show (z : ℂ) ≠ 1 from fun e ↦ hz (Circle.ext e))]
        exact mul_div_mul_left _ _ (inv_ne_zero ht)
    have hs' : ContinuousAt (fun t ↦ dslope f 0 t / dslope g 0 t) (arg (1 : Circle)) := by
      simpa only [Circle.coe_one, arg_one] using hs
    exact (hs'.comp (f := fun z : Circle ↦ arg (z : ℂ)) ha).congr (Eventually.of_forall he)
  · have hz : C.point w ≠ 0 := fun e ↦ h (C.inj (e.trans C.start.symm))
    refine ((continuous_subtype_val.continuousAt.sub (continuousAt_const (y := (1 : ℂ)))).div
      C.continuous.continuousAt hz).congr ?_
    filter_upwards [continuousAt_id.eventually_ne h] with z hz'
    exact (ite_eq_right (show (z : ℂ) ≠ 1 from fun e ↦ hz' (Circle.ext e))).symm

private def den (s : ℝ) (w : Circle) : ℂ := (w : ℂ) + 1 - s * ((w : ℂ) - 1)
private def num (s : ℝ) (w : Circle) : ℂ := (w : ℂ) + 1 + s * ((w : ℂ) - 1)

private lemma same_norm (s : ℝ) (w : Circle) : ‖num s w‖ = ‖den s w‖ := by
  have hw := Complex.sq_norm (w : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at hw
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, num, den, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
    mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im]
  linear_combination -4 * s * hw

private lemma den_ne {s : ℝ} (hs : 0 < s) (w : Circle) : den s w ≠ 0 := by
  intro e
  have hz : num s w = 0 := norm_eq_zero.mp (by rw [same_norm, e, norm_zero])
  have hw : (s : ℂ) * ((w : ℂ) - 1) = 0 := by
    unfold den at e
    unfold num at hz
    linear_combination (hz - e) / 2
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (ofReal_ne_zero.mpr hs.ne'))
  simp [den, h1] at e

private def moveCoord (s : ℝ) (w : Circle) : ℂ :=
  if den s w = 0 then 1 else num s w / den s w

private def move (s : ℝ) (w : Circle) : Circle :=
  ⟨moveCoord s w, by
    change dist (moveCoord s w) 0 = 1
    rw [dist_zero_right]
    by_cases h : den s w = 0
    · rw [moveCoord, ite_eq_left h, norm_one]
    · rw [moveCoord, ite_eq_right h, norm_div, same_norm, div_self (norm_ne_zero_iff.mpr h)]⟩

private lemma move_val {s : ℝ} {w : Circle} (h : den s w ≠ 0) :
    (move s w : ℂ) = num s w / den s w := by
  change moveCoord s w = _
  rw [moveCoord, ite_eq_right h]

private lemma move_mul (s : ℝ) (w : Circle) :
    den s w * ((move s w : ℂ) - 1) = 2 * s * ((w : ℂ) - 1) := by
  by_cases e : den s w = 0
  · have hz : num s w = 0 := norm_eq_zero.mp (by rw [same_norm, e, norm_zero])
    rw [e, zero_mul]
    unfold den at e
    unfold num at hz
    linear_combination e - hz
  · rw [move_val e, mul_sub, mul_div_cancel₀ _ e]
    unfold den num
    ring

private lemma move_inj {s : ℝ} (hs : 0 < s) : Function.Injective (move s) := by
  intro a b hab
  have e := congrArg (fun z : Circle ↦ (z : ℂ)) hab
  change (move s a : ℂ) = (move s b : ℂ) at e
  rw [move_val (den_ne hs a), move_val (den_ne hs b), div_eq_div_iff (den_ne hs a)
    (den_ne hs b)] at e
  apply Circle.ext
  apply mul_left_cancel₀ (show (4 : ℂ) * s ≠ 0 from mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr hs.ne'))
  unfold den num at e
  linear_combination e

private lemma move_cont {p : ℝ × Circle} (h : den p.1 p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × Circle ↦ move q.1 q.2) p := by
  have hd : Continuous (fun q : ℝ × Circle ↦ den q.1 q.2) := by unfold den; fun_prop
  have hn : Continuous (fun q : ℝ × Circle ↦ num q.1 q.2) := by unfold num; fun_prop
  refine IsInducing.subtypeVal.continuousAt_iff.mpr ?_
  refine (hn.continuousAt.div hd.continuousAt h).congr ?_
  filter_upwards [hd.continuousAt.eventually_ne h] with q hq
  exact (move_val hq).symm

private lemma weighted :
    Continuous (fun p : ℝ × Circle ↦ den p.1 p.2 * C.coSlope (move p.1 p.2)) := by
  have hd : Continuous (fun q : ℝ × Circle ↦ den q.1 q.2) := by unfold den; fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  by_cases e : den p.1 p.2 = 0
  · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn C.coSlope_cont.continuousOn
    have ht := (hd.norm.mul (continuous_const (y := M))).continuousAt (x := p)
    rw [ContinuousAt] at ht ⊢
    simp only [Pi.mul_apply, e, norm_zero, zero_mul] at ht ⊢
    refine squeeze_zero_norm (fun q ↦ ?_) ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (mem_univ _)) (norm_nonneg _)
  · exact hd.continuousAt.mul (C.coSlope_cont.continuousAt.comp (move_cont e))

private def bottom (s : ℝ) (w : Circle) : ℂ :=
  (C.speed : ℂ) * (den s w * C.coSlope (move s w)) + (1-s) * I * ((w : ℂ) - 1)

private def coeff (s : ℝ) : ℂ := (s : ℂ) * C.speed - (1 - s) * I

private def morph (s : ℝ) (w : Circle) : ℂ :=
  2 * C.coeff s * ((w : ℂ) - 1) / C.bottom s w + (1 - (s : ℂ))

private lemma at_fixed (s : ℝ) : move s 1 = 1 := by
  apply Circle.ext
  rw [move_val (show den s 1 ≠ 0 by simp [den])]
  simp [num, den]

private lemma move_zero (w : Circle) : move 0 w = 1 := by
  by_cases h : den 0 w = 0
  · apply Circle.ext
    change moveCoord 0 w = (1 : ℂ)
    rw [moveCoord, ite_eq_left h]
  · apply Circle.ext
    rw [move_val h, show num 0 w = den 0 w by simp [num, den], div_self h, Circle.coe_one]

private lemma bottom_zero (w : Circle) : C.bottom 0 w = -2 * I := by
  have hd : (C.speed : ℂ) ≠ 0 := ofReal_ne_zero.mpr C.pos.ne'
  simp only [bottom, den, move_zero, coSlope, Circle.coe_one, ite_true, ofReal_zero, zero_mul,
    sub_zero]
  field_simp
  ring

private def pole (s : ℝ) (a : ℂ) := 2 * (C.speed : ℂ) * s + (1 - s) * I * a

private lemma pole_ne {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (z : Circle) :
    C.pole s (C.point z) ≠ 0 := by
  intro he
  have e := congrArg Complex.re he
  simp only [pole, add_re, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
    one_re, one_im, zero_re, re_ofNat, im_ofNat, zero_mul, mul_zero, sub_zero,
    zero_sub, add_zero, mul_one] at e
  nlinarith [mul_pos C.pos hs, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs') (C.below z)]

private lemma bottom_mul (s : ℝ) (w : Circle) : C.bottom s w * C.point (move s w) =
    ((w : ℂ) - 1) * C.pole s (C.point (move s w)) := by
  unfold bottom pole
  rw [add_mul, mul_assoc _ (den _ _ * _), mul_assoc (den _ _), coSlope_mul, move_mul]
  ring

private lemma bottom_ne {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (w : Circle) : C.bottom s w ≠ 0 := by
  rcases hs.1.eq_or_lt with e | h
  · rw [← e, bottom_zero]
    exact mul_ne_zero (by norm_num) I_ne_zero
  intro he
  have he' := C.bottom_mul s w
  rw [he, zero_mul] at he'
  have h₁ : w = 1 := Circle.ext (sub_eq_zero.mp ((mul_eq_zero.mp he'.symm).resolve_right
    (C.pole_ne h hs.2 _)))
  rw [h₁, bottom, at_fixed] at he
  have hd : (C.speed : ℂ) ≠ 0 := ofReal_ne_zero.mpr C.pos.ne'
  simp [den, coSlope, hd, I_ne_zero] at he

private lemma morph_zero (w : Circle) : C.morph 0 w = (w : ℂ) := by
  unfold morph coeff
  rw [C.bottom_zero, ofReal_zero, zero_mul, sub_zero]
  field_simp
  ring

private lemma morph_eq {s : ℝ} (hs : 0 < s) (h : s ≤ 1) (w : Circle) :
    C.morph s w = 2 * C.coeff s * (C.point (move s w) / C.pole s (C.point (move s w))) +
      (1 - (s : ℂ)) := by
  unfold morph
  rw [mul_div_assoc, (div_eq_div_iff (C.bottom_ne ⟨hs.le,h⟩ w) (C.pole_ne hs h _)).mpr
    (by rw [← C.bottom_mul, mul_comm])]

private lemma morph_inj {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Function.Injective (C.morph s) := by
  intro a b e
  rcases hs.1.eq_or_lt with he | h
  · rw [← he, C.morph_zero, C.morph_zero] at e
    exact Circle.ext e
  have hc : C.coeff s ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp [coeff, h.ne', C.pos.ne'] at hr
  rw [C.morph_eq h hs.2, C.morph_eq h hs.2, add_left_inj,
    mul_right_inj' (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hc),
    div_eq_div_iff (C.pole_ne h hs.2 _) (C.pole_ne h hs.2 _)] at e
  apply move_inj h
  apply C.inj
  have h₀ : 2 * (C.speed : ℂ) * s ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr C.pos.ne')) (ofReal_ne_zero.mpr h.ne')
  apply mul_left_cancel₀ h₀
  unfold pole at e
  linear_combination e

/-- A normalized curve is joined to the unit circle by a continuous family of injections,
parametrized by the closed unit interval. -/
theorem deformation : ∃ H : ℝ → Circle → ℂ,
    ContinuousOn (fun p : ℝ × Circle ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (H s)) ∧
    (∀ w, H 0 w = (w : ℂ)) ∧ H 1 = C.point := by
  refine ⟨C.morph, ?_, fun _ h ↦ C.morph_inj h, C.morph_zero, ?_⟩
  · have hb : Continuous (fun p : ℝ × Circle ↦ C.bottom p.1 p.2) := by
      unfold bottom
      exact (continuous_const.mul C.weighted).add (by fun_prop)
    have ht : Continuous (fun p : ℝ × Circle ↦ 2 * C.coeff p.1 * ((p.2 : ℂ) - 1)) := by
      unfold coeff
      fun_prop
    refine ContinuousOn.add ?_ (show ContinuousOn (fun p : ℝ × Circle ↦ (1:ℂ) - p.1)
      (Icc (0 : ℝ) 1 ×ˢ univ) by fun_prop)
    exact ht.continuousOn.div hb.continuousOn (fun p hp ↦ C.bottom_ne hp.1 _)
  · funext w
    have he : move 1 w = w := by
      apply Circle.ext
      rw [move_val (den_ne zero_lt_one w), div_eq_iff (den_ne zero_lt_one w)]
      unfold den num
      rw [ofReal_one]
      ring
    rw [C.morph_eq zero_lt_one le_rfl, he]
    have hd : (C.speed : ℂ) ≠ 0 := ofReal_ne_zero.mpr C.pos.ne'
    simp only [pole, coeff, ofReal_one, sub_self, zero_mul, one_mul, mul_one, add_zero, sub_zero]
    field_simp

end MathlibExt.Geometry.InscribedRectangles.Curve
