/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.ChordBands
public import MathlibExt.Geometry.InscribedRectangles.CircleDeformation
public import MathlibExt.Geometry.InscribedRectangles.Tournament
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closing the chord bands below height zero

At the seam, keep the curve fixed while changing the tangent to the direction of the
diametrically opposite parameter. Then deform the curve to the unit circle, keeping this
chord rule. Each intermediate circle is injective, so distinct phases remain separated.
Below this collar extend vertically to a prescribed level, contract the planar radius there,
and change the initial angle of the resulting core circle to a common value.
-/

noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Curve

open Linking Real Set
open scoped ComplexConjugate

local notation "turn" => Real.fourierChar

private structure Family (C : Curve) where
  f : ℝ → Circle → ℂ
  cont : Continuous (fun p : ℝ × Circle ↦ f p.1 p.2)
  inj : ∀ u, Function.Injective (f u)
  low : ∀ u, u ≤ 5 / 8 → ∀ z, f u z = (z : ℂ)
  high : ∀ u, 7 / 8 ≤ u → f u = C.point
  radius : ℝ
  large : 2 ≤ radius
  bound : ∀ u z, ‖f u z‖ < radius

private lemma family (C : Curve) : Nonempty (Family C) := by
  obtain ⟨H,hc,hi,h₀,h₁⟩ := C.deformation
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  let g := fun u : ℝ ↦ projIcc (0 : ℝ) 1 zero_le_one (4*u - 5/2)
  refine ⟨⟨fun u z ↦ H (g u) z, ?_, fun u ↦ hi _ (g u).2, ?_, ?_,
    max 2 (M+1), le_max_left _ _, ?_⟩⟩
  · exact hc.comp_continuous (show Continuous (fun p : ℝ × Circle ↦ ((g p.1 : ℝ),p.2)) by
      unfold g; fun_prop) (fun p ↦ ⟨(g p.1).2, mem_univ _⟩)
  · intro u hu z
    have e : (g u : ℝ) = 0 := by
      unfold g
      rw [Set.projIcc_of_le_left zero_le_one (by linarith)]
    rw [e, h₀]
  · intro u hu
    have e : (g u : ℝ) = 1 := by
      unfold g
      rw [Set.projIcc_of_right_le zero_le_one (by linarith)]
    rw [e, h₁]
  · intro u z
    exact lt_of_lt_of_le ((hM (g u,z) ⟨(g u).2,mem_univ _⟩).trans_lt
      (lt_add_one M)) (le_max_right _ _)

namespace Family

variable {C : Curve} (F : Family C)

private def diam (u t : ℝ) : ℂ := F.f u (-turn t) - F.f u (turn t)

private lemma diam_ne (u t : ℝ) : F.diam u t ≠ 0 := by
  intro h
  have he := congrArg (fun z : Circle ↦ (z : ℂ)) (F.inj u (sub_eq_zero.mp h))
  exact (neg_ne_self.mpr (Circle.coe_ne_zero (turn t))) he

private def frame (u t : ℝ) : ℂ := if u ≤ 7/8 then direction (F.diam u t)
  else C.axis (clip (8*(1-u))) t

private lemma frame_cont : Continuous (fun p : ℝ × ℝ ↦ F.frame p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ ↦ F.diam p.1 p.2) := by
    exact (F.cont.comp (show Continuous (fun p : ℝ × ℝ ↦ (p.1, -turn p.2)) by fun_prop)).sub
      (F.cont.comp (show Continuous (fun p : ℝ × ℝ ↦ (p.1, turn p.2)) by fun_prop))
  have h₁ : Continuous (fun p : ℝ × ℝ ↦ direction (F.diam p.1 p.2)) := by
    rw [continuous_iff_continuousAt]
    exact fun p ↦ (direction_cont (F.diam_ne p.1 p.2)).comp
      (f := fun q : ℝ × ℝ ↦ F.diam q.1 q.2) h.continuousAt
  have h₂ : Continuous (fun p : ℝ × ℝ ↦ C.axis (clip (8*(1-p.1))) p.2) :=
    C.axis_cont.comp_continuous (show Continuous (fun p : ℝ × ℝ ↦ (clip (8*(1-p.1)),p.2)) by
      unfold clip; fun_prop) (fun _ ↦ ⟨(projIcc (0 : ℝ) 1 zero_le_one _).2, mem_univ _⟩)
  refine h₁.if_le h₂ continuous_fst continuous_const ?_
  intro p hp
  change p.1 = 7/8 at hp
  simp only [hp, diam, F.high _ le_rfl, show clip (8 * (1 - 7/8)) = 1 by norm_num [clip],
    C.axis_end]

private lemma frame_norm (u t : ℝ) : ‖F.frame u t‖ = 1 := by
  unfold frame
  split
  · exact direction_norm (F.diam_ne _ _)
  · exact C.axis_unit (projIcc (0 : ℝ) 1 zero_le_one _).2 _

private lemma frame_same (u : ℝ) {s t : ℝ} (h : turn s = turn t) : F.frame u s = F.frame u t := by
  unfold frame
  split
  · simp only [diam, h]
  · exact C.axis_congr h _ (projIcc (0 : ℝ) 1 zero_le_one _).2.1

private lemma frame_low {u : ℝ} (hu : u ≤ 5 / 8) (t : ℝ) : F.frame u t = (turn t : ℂ) ^ 2 := by
  rw [frame, ite_eq_left (by linarith), diam, F.low u hu, F.low u hu, Circle.coe_neg]
  rw [show -(turn t : ℂ) - (turn t : ℂ) = (-2 : ℝ) • (turn t : ℂ) by
    rw [Complex.real_smul]; push_cast; ring, direction_scale (by norm_num : (-2 : ℝ) ≠ 0)]
  rw [direction, ← Circle.coe_inv_eq_conj, Circle.coe_inv, div_inv_eq_mul, sq]

private def radial (u : ℝ) := clip (8*u - 1)
private def phase (x u : ℝ) := 1 / 4 + (x-1 / 4) * clip (8*u)
private def height (d u : ℝ) := max (-d) (min (8*u-6) ((8*u-8)/3))

private lemma radial_eq {u : ℝ} (h : 1 / 4 ≤ u) : radial u = 1 := by
  unfold radial clip
  rw [Set.projIcc_of_right_le zero_le_one (by linarith)]

private lemma phase_eq (x : ℝ) {u : ℝ} (h : 1 / 4 ≤ u) : phase x u = x := by
  unfold phase clip
  rw [Set.projIcc_of_right_le zero_le_one (by linarith)]
  dsimp
  ring

private lemma height_low (d : ℝ) {u : ℝ} (h : u ≤ 5 / 8) : height d u = max (-d) (8*u-6) := by
  rw [height, min_eq_left (by linarith)]

private lemma height_high {d u : ℝ} (hd : 2 ≤ d) (h : 5 / 8 ≤ u) :
    height d u = (8*u-8)/3 := by
  rw [height, min_eq_right (by linarith), max_eq_right (by linarith)]

private def center (u t : ℝ) : ℂ := radial u • F.f u (turn t)
private def dir (x u t : ℝ) : ℂ := F.frame u t * (turn (phase x u) : ℂ)
private def lower (x d u t : ℝ) := tube F.radius (F.center u t) (F.dir x u t) (height d u)

private lemma dir_norm (x u t : ℝ) : ‖F.dir x u t‖ = 1 := by
  rw [dir, norm_mul, F.frame_norm, Circle.norm_coe, one_mul]

private lemma center_bound (u t : ℝ) : ‖F.center u t‖ < F.radius := by
  rw [center, norm_smul, radial, Real.norm_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one _).2.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
    (projIcc (0 : ℝ) 1 zero_le_one _).2.2) (F.bound _ _)

private lemma lower_cont (x d : ℝ) : Continuous (fun p : ℝ × ℝ ↦ F.lower x d p.1 p.2) := by
  have hf : Continuous (fun p : ℝ × ℝ ↦ F.f p.1 (turn p.2)) :=
    F.cont.comp (show Continuous (fun p : ℝ × ℝ ↦ (p.1, turn p.2)) by fun_prop)
  have hg := F.frame_cont
  unfold lower center dir radial phase height clip
  apply tube_cont <;> fun_prop

private lemma lower_end (x d t : ℝ) (hd : 2 ≤ d) :
    F.lower x d 1 t = (C.bands F.radius).point x 0 t := by
  rw [C.band_base, lower, center, dir, radial_eq (by norm_num), one_smul,
    phase_eq x (by norm_num), F.high 1 (by norm_num), height_high hd (by norm_num),
    frame, ite_eq_right (by norm_num)]
  norm_num [clip]

private def glue (x d u t : ℝ) : Space :=
  if u ≤ 1 then F.lower x d u t else (C.bands F.radius).point x (u-1) t

private lemma glue_high (x d : ℝ) (hd : 2 ≤ d) {u : ℝ} (hu : 1 ≤ u) (t : ℝ) :
    F.glue x d u t = (C.bands F.radius).point x (u-1) t := by
  rcases hu.eq_or_lt with rfl | h
  · simp only [glue, le_refl, ite_true, F.lower_end x d t hd, sub_self]
  · rw [glue, ite_eq_right h.not_ge]

private lemma band_cont (B : Bands) (x : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ B.point x (p.1-1) p.2) :=
  B.continuous.comp (show Continuous (fun p : ℝ × ℝ ↦ (x,p.1-1,p.2)) by fun_prop)

private lemma glue_cont (x d : ℝ) (hd : 2 ≤ d) :
    Continuous (fun p : ℝ × ℝ ↦ F.glue x d p.1 p.2) := by
  refine (F.lower_cont x d).if_le (band_cont _ x) continuous_fst continuous_const ?_
  intro p hp
  simp only [show p.1 = 1 from hp, sub_self, F.lower_end x d _ hd]

private lemma core (x d t : ℝ) (hd : d ≤ 4) :
    F.glue x d 0 t = tube F.radius 0 ((turn t : ℂ) ^ 2 * Complex.I) (-d) := by
  have hp : phase x 0 = 1 / 4 := by norm_num [phase, clip]
  have hr : radial 0 = 0 := by norm_num [radial, clip]
  have hi : (turn (1 / 4) : ℂ) = Complex.I := by
    rw [Real.fourierChar_apply', Circle.coe_exp, show 2*π*(1 / 4) = π/2 by ring, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  rw [glue, ite_eq_left zero_le_one, lower, height_low d (by norm_num), max_eq_left (by linarith),
    dir, F.frame_low (by norm_num), hp, hi, center, hr, zero_smul]

private def track (x d : ℝ) (hd : d ∈ Icc (2 : ℝ) 4) : Track where
  atPoint p := F.glue x d p.1 p.2
  continuous := (F.glue_cont x d hd.1).continuousOn
  seam u := by
    by_cases h : u ≤ 1
    · have he : turn 1 = turn 0 := by simp [Real.fourierChar_apply', Circle.exp_two_pi]
      simp only [glue, ite_eq_left h, lower, dir, F.frame_same u he, center, he]
    · rw [F.glue_high x d hd.1 (le_of_not_ge h), F.glue_high x d hd.1 (le_of_not_ge h),
        (C.bands F.radius).seam]
  twice u hu j := by
    rcases hu with rfl | rfl
    · simp only [F.core x d _ hd.2, turn_half, Circle.coe_neg, neg_sq]
    · rw [F.glue_high x d hd.1 (by norm_num), F.glue_high x d hd.1 (by norm_num),
        show (2:ℝ)-1 = 1 by norm_num, (C.bands F.radius).twice]

private lemma closes (x d : ℝ) (hd : d ∈ Icc (2 : ℝ) 4) :
    (F.track x d hd).Closes (C.bands F.radius) x := by
  constructor
  · intro u hu t
    change F.glue x d (1+u) t = _
    rw [F.glue_high x d hd.1 (by linarith [hu.1]), add_sub_cancel_left]
  · intro u hu t
    change F.glue x d u t 3 ≤ 0
    rw [glue, ite_eq_left hu.2]
    change height d u ≤ 0
    exact max_le (by linarith [hd.1]) (min_le_of_right_le (by linarith [hu.2]))

private lemma tube_circle (R h : ℝ) (t : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    (tube R (turn t) z h 0) ^ 2 + (tube R (turn t) z h 1) ^ 2 = (R + cos (2 * π * t)) ^ 2 ∧
      tube R (turn t) z h 2 = sin (2 * π * t) := by
  let w := ((R + (turn t : ℂ).re : ℝ) : ℂ) * z
  change w.re ^ 2 + w.im ^ 2 = _ ∧ (turn t : ℂ).im = _
  have e : (turn t : ℂ).re = cos (2*π*t) := by
    rw [Real.fourierChar_apply', Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  constructor
  · rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    unfold w
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, e]
  · rw [Real.fourierChar_apply', Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private lemma circle_core (R d t : ℝ) :
    let p := tube R 0 ((turn t : ℂ) ^ 2 * Complex.I) (-d)
    p 0 = -R * sin (4 * π * t) ∧ p 1 = R * cos (4 * π * t) ∧ p 2 = 0 ∧ p 3 = -d := by
  have e : (turn t : ℂ) ^ 2 = Complex.exp (((4*π*t : ℝ) : ℂ) * Complex.I) := by
    rw [Real.fourierChar_apply', Circle.coe_exp, sq, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add,
      show 2*π*t + 2*π*t = 4*π*t by ring]
  rw [e]
  generalize 4 * π * t = θ
  simp [tube, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

private lemma glue_level (x d u t : ℝ) (hu : u ≤ 1) : F.glue x d u t 3 = height d u := by
  rw [glue, ite_eq_left hu]
  rfl

private lemma positive (x u t : ℝ) : 0 ≤ (C.bands F.radius).point x u t 3 :=
  norm_nonneg _

private lemma reference (x d : ℝ) (hd : d ∈ Icc (2 : ℝ) 4) :
    (F.track x d hd).Reference F.radius d := by
  constructor
  · intro t
    simp only [track, F.core x d t hd.2]
    exact circle_core _ _ _
  · intro u hu t
    change -d ≤ F.glue x d u t 3
    by_cases h : u ≤ 1
    · rw [F.glue_level x d u t h]
      exact le_max_left _ _
    rw [F.glue_high x d hd.1 (le_of_not_ge h)]
    exact le_trans (by linarith [hd.1]) (F.positive _ _ _)
  · intro u hu t
    change F.glue x d u t 3 = _
    rw [F.glue_level x d u t (by linarith [hu.2]), height_low d hu.2]
  · intro u hu t
    change -1 ≤ F.glue x d u t 3
    by_cases h : u ≤ 1
    · rw [F.glue_level x d u t h, height_high hd.1 hu.1]
      linarith [hu.1]
    rw [F.glue_high x d hd.1 (le_of_not_ge h)]
    exact le_trans (by norm_num) (F.positive _ _ _)
  · intro u hu h t
    have he : F.center u t = turn t := by
      rw [center, radial_eq (by linarith [hd.2]), one_smul, F.low u hu.2]
    simp only [track, glue, ite_eq_left (by linarith [hu.2] : u ≤ 1), lower, he]
    exact tube_circle _ _ _ _ (F.dir_norm _ _ _)

private lemma level_pair {d e u v : ℝ} (hd : 2 ≤ d) (he : 2 ≤ e)
    (eq : height d u = height e v) :
    (5 / 8 ≤ u ∧ u = v) ∨ (u ≤ 5 / 8 ∧ v ≤ 5 / 8) := by
  by_cases hu : u ≤ 5 / 8 <;> by_cases hv : v ≤ 5 / 8
  · exact Or.inr ⟨hu,hv⟩
  · rw [height_low _ hu, height_high he (le_of_not_ge hv)] at eq
    have : max (-d) (8*u-6) ≤ -1 := max_le (by linarith) (by linarith)
    linarith
  · rw [height_high hd (le_of_not_ge hu), height_low _ hv] at eq
    have : max (-e) (8*v-6) ≤ -1 := max_le (by linarith) (by linarith)
    linarith
  · rw [height_high hd (le_of_not_ge hu), height_high he (le_of_not_ge hv)] at eq
    exact Or.inl ⟨le_of_not_ge hu, by linarith⟩

private lemma center_norm {u : ℝ} (hu : u ≤ 5 / 8) (t : ℝ) : ‖F.center u t‖ = radial u := by
  rw [center, F.low u hu, norm_smul, Circle.norm_coe, mul_one]
  exact Real.norm_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one _).2.1

private lemma lower_inj {x y d e u v t s : ℝ} (hd : d ∈ Icc (2 : ℝ) 4)
    (he : e ∈ Icc (2 : ℝ) 4) (hde : d < e) (h : F.lower x d u t = F.lower y e v s) :
    turn x = turn y := by
  obtain ⟨hc,hv,hh⟩ := tube_inj (F.center_bound u t) (F.center_bound v s)
    (F.dir_norm x u t) (F.dir_norm y v s) h
  have hw : 1 / 4 ≤ u ∧ 1 / 4 ≤ v ∧ F.frame u t = F.frame v s := by
    rcases level_pair hd.1 he.1 hh with ⟨hu,rfl⟩ | ⟨hu,hv'⟩
    · have ht : 1 / 4 ≤ u := by linarith
      simp only [center, radial_eq ht, one_smul] at hc
      exact ⟨ht,ht,F.frame_same u (F.inj u hc)⟩
    · have hv₁ : 1 / 4 ≤ v := by
        by_contra! h'
        rw [height_low _ hu, height_low _ hv', max_eq_left (by linarith [he.2] : 8*v-6 ≤ -e)] at hh
        linarith [le_max_left (-d) (8*u-6)]
      have hrad := congrArg norm hc
      rw [F.center_norm hu, F.center_norm hv', radial_eq hv₁] at hrad
      have hu₁ : 1 / 4 ≤ u := by
        by_contra! h'
        have lt : radial u < 1 := max_lt zero_lt_one (min_lt_of_right_lt (by linarith))
        exact lt.ne hrad
      rw [center, center, radial_eq hu₁, radial_eq hv₁, one_smul, one_smul,
        F.low u hu, F.low v hv'] at hc
      refine ⟨hu₁,hv₁,?_⟩
      rw [F.frame_low hu, F.frame_low hv', hc]
  rw [dir, dir, phase_eq _ hw.1, phase_eq _ hw.2.1, hw.2.2] at hv
  have hn : F.frame v s ≠ 0 := norm_ne_zero_iff.mp (by rw [F.frame_norm]; norm_num)
  exact Circle.ext (mul_left_cancel₀ hn hv)

private lemma negative (x : ℝ) {d u : ℝ} (hd : 2 ≤ d) (hu : u < 1) (t : ℝ) :
    F.glue x d u t 3 < 0 := by
  rw [F.glue_level x d u t hu.le]
  exact max_lt (by linarith) (min_lt_of_right_lt (by linarith))

private lemma separate {x y d e : ℝ} (hd : d ∈ Icc (2 : ℝ) 4) (he : e ∈ Icc (2 : ℝ) 4)
    (hde : d < e) (hs : (C.bands F.radius).Separate x y) :
    Disjoint (F.track x d hd).carrier (F.track y e he).carrier := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩ ⟨⟨v,s⟩,⟨hv,hs'⟩,eq⟩
  change F.glue y e v s = F.glue x d u t at eq
  change u ∈ Icc (0:ℝ) 2 at hu
  change v ∈ Icc (0:ℝ) 2 at hv
  rcases lt_or_ge u 1 with l | l <;> rcases lt_or_ge v 1 with r | r
  · rw [glue, glue, ite_eq_left r.le, ite_eq_left l.le] at eq
    have hturn := F.lower_inj hd he hde eq.symm
    have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    apply hs _ h₀ _ h₀ _ h₀ _ h₀
    rw [C.band_base, C.band_base, hturn]
  · rw [F.glue_high y e he.1 r] at eq
    have hn := F.negative x hd.1 l t
    rw [← eq] at hn
    exact (F.positive _ _ _).not_gt hn
  · rw [F.glue_high x d hd.1 l] at eq
    have hn := F.negative y he.1 r s
    rw [eq] at hn
    exact (F.positive _ _ _).not_gt hn
  · rw [F.glue_high y e he.1 r, F.glue_high x d hd.1 l] at eq
    exact hs (u-1) ⟨by linarith, by linarith [hu.2]⟩ t ht
      (v-1) ⟨by linarith, by linarith [hv.2]⟩ s hs' eq.symm

end Family

/-- A large enough tube contains the whole normalized curve strictly inside its radial
bound, and the associated positive band family has a reference completion. -/
public theorem exists_completion (C : Curve) :
    ∃ R, (∀ z, ‖C.point z‖ < R) ∧ Nonempty (C.bands R).Completion := by
  obtain ⟨F⟩ := family C
  have h₂ : (2:ℝ) ∈ Icc (2:ℝ) 4 := by constructor <;> norm_num
  let g := fun x d ↦ if hd : d ∈ Icc (2 : ℝ) 4 then F.track x d hd else F.track x 2 h₂
  have he (x d : ℝ) (h : d ∈ Icc (2 : ℝ) 4) : g x d = F.track x d h := by
    simp only [g, h, dite_true]
  refine ⟨F.radius, ?_, ⟨⟨F.radius, F.large, C.band_periodic F.radius, g, ?_, ?_, ?_⟩⟩⟩
  · intro z
    rw [← F.high 1 (by norm_num)]
    exact F.bound _ _
  · intro x d hd
    rw [he x d hd]
    exact F.closes x d hd
  · intro x d hd
    rw [he x d hd]
    exact F.reference x d hd
  · intro x y d e hd he' hde hs
    rw [he x d hd, he y e he']
    exact F.separate hd he' hde hs

end MathlibExt.Geometry.InscribedRectangles.Curve
