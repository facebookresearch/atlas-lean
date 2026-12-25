/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.RegularCurve
public import MathlibExt.Geometry.InscribedRectangles.Linking
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The band of unoriented chords

The coordinates are the midpoint, the squared unit direction, and the length of a chord.
At a collapsed chord the tangent gives the limiting direction. Writing the direction in
terms of a divided difference gives joint continuity at the diagonal by strict differentiability.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles

open Linking Filter Topology Set Real
open scoped ComplexConjugate ContDiff

local notation "turn" => Real.fourierChar

private lemma exp_pi : Circle.exp π = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

/-- Adding half a turn negates the point of the circle, by `Circle.exp_add`. -/
theorem turn_half (t : ℝ) : turn (1/2+t) = -turn t := by
  rw [AddChar.map_add_eq_mul, show turn (1/2) = -1 by
    rw [Real.fourierChar_apply', show 2*π*(1/2) = π by ring, exp_pi], neg_one_mul]

/-- A positive rotation of at most half a turn is not the identity, by
`Circle.exp_injOn_Ico`. -/
theorem turn_ne {t : ℝ} (ht : 0 < t) (h : t ≤ 1 / 2) : turn t ≠ 1 := by
  intro e
  have h₀ : 0 < 2 * π * t := by positivity
  have h₁ : 2 * π * t < 2 * π := by nlinarith [pi_pos]
  have hz := Circle.exp_injOn_Ico (a := 0) (b := 2*π) (by simp) ⟨h₀.le, h₁⟩
    ⟨le_rfl, Real.two_pi_pos⟩ (e.trans Circle.exp_zero.symm)
  exact h₀.ne' hz

/-- The square of a nonzero vector's unit direction, with value zero at zero. -/
def direction (z : ℂ) : ℂ := z / conj z

/-- A nonzero vector has unit squared direction. -/
theorem direction_norm {z : ℂ} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  rw [direction, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz)]

/-- Multiplying a vector by any nonzero real scalar preserves its squared direction. -/
theorem direction_scale {r : ℝ} (hr : r ≠ 0) (z : ℂ) : direction (r • z) = direction z := by
  rw [Complex.real_smul, direction, map_mul, Complex.conj_ofReal,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr)]
  rfl

/-- The squared direction is continuous away from zero. -/
theorem direction_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt direction z :=
  continuousAt_id.div Complex.continuous_conj.continuousAt (by simpa using hz)

/-- Cylindrical coordinates: multiply `v` by `R + m.re` to get the first two coordinates,
then use `m.im` and the height as the last two. -/
def tube (R : ℝ) (m v : ℂ) (h : ℝ) : Space :=
  ![((R + m.re : ℝ) * v).re, ((R + m.re : ℝ) * v).im, m.im, h]

/-- At fixed radius, continuous center, direction, and height give continuous tube coordinates. -/
@[fun_prop] theorem tube_cont {X : Type} [TopologicalSpace X] {m v : X → ℂ} {h : X → ℝ}
    (R : ℝ) (hm : Continuous m) (hv : Continuous v) (hh : Continuous h) :
    Continuous (fun x ↦ tube R (m x) (v x) (h x)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (show Continuous (fun x ↦ (((R + (m x).re : ℝ) : ℂ) * v x).re) by fun_prop)
  · exact (show Continuous (fun x ↦ (((R + (m x).re : ℝ) : ℂ) * v x).im) by fun_prop)
  · exact Complex.continuous_im.comp hm
  · exact hh

/-- With unit directions and both center norms strictly below the tube radius, equal tube
coordinates imply equal centers, directions, and heights. -/
theorem tube_inj {R h k : ℝ} {a b v w : ℂ} (ha : ‖a‖ < R) (hb : ‖b‖ < R)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (e : tube R a v h = tube R b w k) :
    a = b ∧ v = w ∧ h = k := by
  have e₁ : ((R + a.re : ℝ) : ℂ) * v = ((R + b.re : ℝ) : ℂ) * w :=
    Complex.ext (congrFun e 0) (congrFun e 1)
  have h₁ : 0 < R + a.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm a)).1]
  have h₂ : 0 < R + b.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm b)).1]
  have he := congrArg norm e₁
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hv, hw, mul_one, abs_of_pos h₁,
    abs_of_pos h₂, add_right_inj] at he
  rw [← he] at e₁
  exact ⟨Complex.ext he (congrFun e 2), mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h₁.ne') e₁,
    congrFun e 3⟩

private lemma divided_cont {f : ℝ → ℂ} (h : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ ↦ dslope f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a,b⟩
  by_cases e : b = a
  · subst b
    have hs := h.contDiffAt.hasStrictDerivAt (h.differentiable one_ne_zero a).hasDerivAt one_ne_zero
    rw [ContinuousAt, dslope_same]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hu := hs.hasStrictFDerivAt.isLittleO.bound (half_pos hε)
    have hd : Tendsto (fun p : ℝ × ℝ ↦ deriv f p.1) (𝓝 (a,a)) (𝓝 (deriv f a)) :=
      ((h.continuous_deriv le_rfl).comp continuous_fst).continuousAt
    have hp : Tendsto (fun p : ℝ × ℝ ↦ (p.2,p.1)) (𝓝 (a,a)) (𝓝 (a,a)) :=
      (continuous_snd.prodMk continuous_fst).continuousAt
    filter_upwards [hp.eventually hu, (Metric.tendsto_nhds.mp hd ε hε)] with p hx hy
    by_cases he : p.2 = p.1
    · rwa [he, dslope_same]
    have ht : 0 < ‖p.2 - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply le_of_mul_le_mul_left _ ht
    rw [← norm_smul, smul_sub, sub_smul_dslope, mul_comm ‖p.2 - p.1‖]
    exact hx
  · have hc : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2 - p.1)⁻¹ • (f p.2 - f p.1)) (a,b) :=
      ((continuous_snd.sub continuous_fst).continuousAt.inv₀ (sub_ne_zero.mpr e)).smul
        ((h.continuous.comp continuous_snd).sub (h.continuous.comp continuous_fst)).continuousAt
    apply hc.congr
    filter_upwards [(continuous_snd.sub continuous_fst).continuousAt.eventually_ne
      (show b - a ≠ 0 from sub_ne_zero.mpr e)] with p hp
    rw [dslope_of_ne _ (sub_ne_zero.mp hp), slope_def_module]

namespace Curve

variable (C : Curve)

/-- Chord displacement at angular fraction `t`, advancing `u` half turns. -/
def chord (u t : ℝ) := C.point (turn t * Circle.exp (π*u)) - C.point (turn t)

/-- Midpoint of the chord starting at angular fraction `t` and advancing `u` half turns. -/
def middle (u t : ℝ) := (C.point (turn t * Circle.exp (π*u)) + C.point (turn t)) / 2

/-- Squared direction of the angular divided difference, using the tangent at depth zero. -/
def axis (u t : ℝ) := direction (dslope (C.point ∘ Circle.exp) (2*π*t) (2*π*t + π*u))

/-- Advancing a positive fraction of at most one half turn gives a nonzero chord. -/
theorem chord_ne {u : ℝ} (hu : 0 < u) (h : u ≤ 1) (t : ℝ) : C.chord u t ≠ 0 := by
  intro hz
  have he := C.inj (sub_eq_zero.mp hz)
  have e : Circle.exp (π*u) = 1 := mul_left_cancel (he.trans (mul_one (turn t)).symm)
  apply turn_ne (t := u/2) (by positivity) (by linarith)
  rwa [Real.fourierChar_apply', show 2*π*(u/2) = π*u by ring]

/-- At positive depth the divided difference and the chord have the same squared direction. -/
theorem axis_chord {u : ℝ} (hu : 0 < u) (t : ℝ) : C.axis u t = direction (C.chord u t) := by
  have h : 2*π*t + π*u ≠ 2*π*t := by linarith [mul_pos pi_pos hu]
  rw [axis, dslope_of_ne _ h, slope_def_module,
    direction_scale (inv_ne_zero (sub_ne_zero.mpr h)), Function.comp_apply, Function.comp_apply,
    Circle.exp_add]
  rfl

private lemma dslope_ne {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    dslope (C.point ∘ Circle.exp) (2*π*t) (2*π*t + π*u) ≠ 0 := by
  rcases hu.1.eq_or_lt with rfl | h
  · rw [mul_zero, add_zero, dslope_same]
    exact C.regular _
  · have he : 2*π*t + π*u ≠ 2*π*t := by linarith [mul_pos pi_pos h]
    rw [dslope_of_ne _ he, slope_def_module, Function.comp_apply, Function.comp_apply,
      Circle.exp_add]
    exact smul_ne_zero (inv_ne_zero (sub_ne_zero.mpr he)) (C.chord_ne h hu.2 t)

/-- The chord axis has norm one throughout the closed depth interval. -/
theorem axis_unit {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : ‖C.axis u t‖ = 1 :=
  direction_norm (C.dslope_ne hu t)

/-- The axis is jointly continuous in depth in `[0,1]` and the real angular parameter. -/
theorem axis_cont : ContinuousOn (fun p : ℝ × ℝ ↦ C.axis p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  intro p hp
  have hd := (divided_cont C.smooth).comp (show Continuous (fun q : ℝ × ℝ ↦
    (2*π*q.2, 2*π*q.2 + π*q.1)) by fun_prop)
  exact ((direction_cont (C.dslope_ne hp.1 p.2)).comp (x := p)
    (f := fun q : ℝ × ℝ ↦ dslope (C.point ∘ Circle.exp) (2*π*q.2) (2*π*q.2 + π*q.1))
    hd.continuousAt).continuousWithinAt

/-- Equal starting points on the parameter circle give equal axes at any nonnegative depth. -/
theorem axis_congr {s t : ℝ} (h : turn s = turn t) (u : ℝ) (hu : 0 ≤ u) :
    C.axis u s = C.axis u t := by
  rcases hu.eq_or_lt with rfl | hp
  · let g := C.point ∘ Circle.exp
    have hh : (fun r ↦ g (2*π*s+r)) = (fun r ↦ g (2*π*t+r)) := by
      funext r
      change Circle.exp (2*π*s) = Circle.exp (2*π*t) at h
      simp only [g, Function.comp_apply, Circle.exp_add, h]
    have hd (x : ℝ) : deriv (fun r ↦ g (x+r)) 0 = deriv g x := by
      have e := ((C.smooth.differentiable one_ne_zero (x + 0)).hasDerivAt).scomp 0
        ((hasDerivAt_id' (0 : ℝ)).const_add x)
      simpa only [add_zero, one_smul, g, Function.comp_def] using e.deriv
    simp only [axis, mul_zero, add_zero, dslope_same]
    exact congrArg direction ((hd _).symm.trans ((congrArg (fun f ↦ deriv f 0) hh).trans (hd _)))
  · rw [C.axis_chord hp, C.axis_chord hp, chord, chord, h]

/-- At depth one, the axis comes from the chord to the antipodal parameter. -/
theorem axis_end (t : ℝ) : C.axis 1 t = direction (C.point (-turn t) - C.point (turn t)) := by
  rw [C.axis_chord zero_lt_one, chord, mul_one, exp_pi, mul_neg_one]

/-- Depth is clamped by `Set.projIcc` onto `[0,1]` and read back as a real coordinate. -/
abbrev clip (u : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one u

/-- The positive band in cylindrical coordinates, with the depth clamped to `[0,1]`.
The phase rotates the squared direction by `x` full turns. -/
def bands (R : ℝ) : Bands where
  point x u t := tube R (C.middle (clip u) t) (C.axis (clip u) t * (turn x : ℂ))
    ‖C.chord (clip u) t‖
  continuous := by
    have hc := C.continuous
    have hd : Continuous (fun p : ℝ × ℝ × ℝ ↦ C.axis (clip p.2.1) p.2.2) :=
      C.axis_cont.comp_continuous (show Continuous (fun p : ℝ × ℝ × ℝ ↦ (clip p.2.1, p.2.2))
        by unfold clip; fun_prop) (fun p ↦ ⟨(projIcc (0 : ℝ) 1 zero_le_one p.2.1).2, mem_univ _⟩)
    apply tube_cont
    · unfold middle clip
      fun_prop
    · exact hd.mul (show Continuous (fun p : ℝ × ℝ × ℝ ↦ (turn p.1 : ℂ)) by fun_prop)
    · unfold chord clip
      fun_prop
  seam x u := by
    have h : turn 1 = turn 0 := by simp [Real.fourierChar_apply', Circle.exp_two_pi]
    rw [C.axis_congr h _ (projIcc (0 : ℝ) 1 zero_le_one u).2.1, middle, middle, chord, chord, h]
  twice x t := by
    simp only [clip, Set.projIcc_right]
    simp only [C.axis_end, middle, chord, mul_one, exp_pi, mul_neg_one, turn_half, neg_neg]
    have hn (z : ℂ) : direction (-z) = direction z := by simp [direction]
    rw [add_comm (C.point (turn t)), norm_sub_rev, ← neg_sub (C.point (-turn t)), hn]
  base x t := by
    change ‖C.chord (clip 0) t‖ = 0
    simp [clip, chord]
  high x t := by
    change 0 < ‖C.chord (clip 1) t‖
    simp only [clip, Set.projIcc_right]
    exact norm_pos_iff.mpr (C.chord_ne zero_lt_one le_rfl t)

/-- Coordinates at an actual chord parameter, including the tangent at depth zero. -/
theorem band_eq (R x : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (C.bands R).point x u t = tube R (C.middle u t) (C.axis u t * (turn x : ℂ)) ‖C.chord u t‖ := by
  simp only [bands, clip, Set.projIcc_of_mem zero_le_one hu]

/-- At depth zero the center is the curve point and the squared tangent direction is
rotated by the phase `x`. -/
theorem band_base (R x t : ℝ) :
    (C.bands R).point x 0 t = tube R (C.point (turn t)) (C.axis 0 t * (turn x : ℂ)) 0 := by
  rw [C.band_eq R x ⟨le_rfl, zero_le_one⟩]
  simp only [middle, chord, mul_zero, Circle.exp_zero, mul_one, sub_self, norm_zero]
  rw [add_self_div_two]

/-- The radius bound on the curve also bounds every chord midpoint. -/
theorem middle_bound {R : ℝ} (h : ∀ z, ‖C.point z‖ < R) (u t : ℝ) : ‖C.middle u t‖ < R := by
  rw [middle, norm_div, Complex.norm_ofNat, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact lt_of_le_of_lt (norm_add_le _ _) (by rw [mul_two]; exact add_lt_add (h _) (h _))

/-- Increasing the phase by one full turn does not change the band. -/
theorem band_periodic (R x : ℝ) : (C.bands R).point (x + 1) = (C.bands R).point x := by
  funext u t
  simp only [bands, AddChar.map_add_eq_mul, show turn 1 = 1 by
    rw [Real.fourierChar_apply', mul_one, Circle.exp_two_pi], mul_one]

end Curve

end MathlibExt.Geometry.InscribedRectangles
