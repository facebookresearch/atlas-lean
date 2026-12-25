/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.ChordBands
public import MathlibExt.Geometry.InscribedRectangles.AspectMeasure
public import Mathlib.Probability.Distributions.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From an intersection of chord bands to a rectangle

The two equal-length chords through their common midpoint become diagonals. Squaring
their directions forgets only their signs. Rotate the bisector so the vertical side
is the longer one and the ratio of the horizontal to the vertical side is the tangent
of half the angle between the diagonals.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles

open Set Real Linking
open scoped ComplexConjugate

local notation "turn" => Real.fourierChar

private lemma square_dir (z : ℂ) (hz : z ≠ 0) :
    direction z * (‖z‖ : ℂ) ^ 2 = z ^ 2 := by
  rw [← Complex.mul_conj', direction, mul_comm z (conj z), ← mul_assoc,
    div_mul_cancel₀ _ (by simpa using hz), sq]

private lemma angle_eq {r : ℝ} :
    (turn (r / 2) : ℂ) = (Complex.exp (((r * π / 4 : ℝ) : ℂ) * Complex.I) ^ 2) ^ 2 := by
  rw [Real.fourierChar_apply', Circle.coe_exp, sq, sq, ← Complex.exp_add, ← Complex.exp_add,
    ← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
    show r*π/4 + r*π/4 + (r*π/4 + r*π/4) = 2*π*(r / 2) by ring]

private lemma axes {d e : ℂ} {r : ℝ} (hd : d ≠ 0) (he : e ≠ 0) (hn : ‖d‖ = ‖e‖)
    (h : direction d = direction e * (turn (r / 2) : ℂ)) :
    d = e * Complex.exp (((r * π / 4 : ℝ) : ℂ) * Complex.I) ^ 2 ∨
    d = -(e * Complex.exp (((r * π / 4 : ℝ) : ℂ) * Complex.I) ^ 2) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← square_dir d hd, hn, h, mul_pow, ← square_dir e he, angle_eq]
  ring

private lemma chord_ends (C : Curve) {u t : ℝ} (v : ℂ) :
    C.middle u t + v + C.chord u t / 2 ∈ Set.range (fun w ↦ C.point w + v) ∧
    C.middle u t + v - C.chord u t / 2 ∈ Set.range (fun w ↦ C.point w + v) := by
  constructor
  · refine ⟨turn t * Circle.exp (π*u), ?_⟩
    unfold Curve.middle Curve.chord
    ring
  · refine ⟨turn t, ?_⟩
    unfold Curve.middle Curve.chord
    ring

private lemma nonzero_chord {C : Curve} {u t s w x r : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hm : C.middle u t = C.middle w s)
    (hn : ‖C.chord u t‖ = ‖C.chord w s‖)
    (hd : C.axis u t * (turn x : ℂ) = C.axis w s * (turn (x + r / 2) : ℂ)) : 0 < u := by
  by_contra! h
  have e := le_antisymm h hu.1
  subst u
  have ez : C.chord 0 t = 0 := by simp [Curve.chord]
  rw [ez, norm_zero, eq_comm, norm_eq_zero] at hn
  have hz : w = 0 := by
    by_contra h'
    exact C.chord_ne (lt_of_le_of_ne hw.1 (Ne.symm h')) hw.2 s hn
  subst w
  have ht : turn t = turn s := by
    apply C.inj
    simpa only [Curve.middle, mul_zero, Circle.exp_zero, mul_one, add_self_div_two] using hm
  rw [C.axis_congr ht 0 le_rfl, AddChar.map_add_eq_mul, Circle.coe_mul, ← mul_assoc] at hd
  have hnz : C.axis 0 s * (turn x : ℂ) ≠ 0 := mul_ne_zero
    (norm_ne_zero_iff.mp (by rw [C.axis_unit ⟨le_rfl,zero_le_one⟩]; norm_num))
    (Circle.coe_ne_zero _)
  exact turn_ne (t := r / 2) (by positivity) (by linarith) (Circle.ext
    (mul_left_cancel₀ hnz (hd.symm.trans (mul_one _).symm)))

private lemma diagonals {C : Curve} {R r : ℝ} (hR : ∀ z, ‖C.point z‖ < R)
    (hr : r ∈ (C.bands R).hits) (hpos : 0 < r) (v : ℂ) :
    ∃ m e : ℂ, e ≠ 0 ∧
      let d := e * Complex.exp (((r * π / 4 : ℝ) : ℂ) * Complex.I) ^ 2
      let S := Set.range (fun z ↦ C.point z + v)
      m + e/2 ∈ S ∧ m - e/2 ∈ S ∧ m + d/2 ∈ S ∧ m - d/2 ∈ S := by
  obtain ⟨h₁,h⟩ := hr
  unfold Bands.Missing Bands.Separate at h
  push Not at h
  obtain ⟨x,u,hu,t,_,w,hw,s,_,h⟩ := h
  rw [C.band_eq R _ hu, C.band_eq R _ hw] at h
  have hunit (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (b x : ℝ) :
      ‖C.axis a b * (turn x : ℂ)‖ = 1 := by
    rw [norm_mul, C.axis_unit ha, Circle.norm_coe, mul_one]
  obtain ⟨hm,hd,hn⟩ := tube_inj (C.middle_bound hR _ _) (C.middle_bound hR _ _)
    (hunit _ hu _ _) (hunit _ hw _ _) h
  have hp := nonzero_chord hu hw hpos h₁.2 hm hn hd
  have hq : 0 < w := by
    rcases hw.1.eq_or_lt with rfl | he
    · have hne := C.chord_ne hp hu.2 t
      have ez : C.chord 0 s = 0 := by simp [Curve.chord]
      rw [ez,norm_zero] at hn
      exact (hne (norm_eq_zero.mp hn)).elim
    · exact he
  have e := C.chord_ne hq hw.2 s
  refine ⟨C.middle w s + v, C.chord w s, e, ?_⟩
  have h₂ := chord_ends C (u := u) (t := t) v
  rw [hm] at h₂
  rw [C.axis_chord hp, C.axis_chord hq, AddChar.map_add_eq_mul, Circle.coe_mul,
    mul_comm (turn x : ℂ) _, ← mul_assoc] at hd
  have h₃ := axes (C.chord_ne hp hu.2 t) e hn (mul_right_cancel₀ (Circle.coe_ne_zero _) hd)
  obtain ⟨p,q⟩ := chord_ends C (u := w) (t := s) v
  refine ⟨p,q,?_⟩
  rcases h₃ with h₃ | h₃
  · rwa [h₃] at h₂
  · rw [h₃, neg_div, ← sub_eq_add_neg, sub_neg_eq_add] at h₂
    exact h₂.symm

private lemma rotate (θ : ℝ) (z : ℂ) :
    ContinuousLinearMap.rotation (-θ) (Complex.equivRealProdCLM z) =
      Complex.equivRealProdCLM (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  rw [ContinuousLinearMap.rotation_apply, Complex.equivRealProdCLM_apply,
    Complex.equivRealProdCLM_apply, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]
  simp only [smul_eq_mul, neg_neg, neg_mul, sub_eq_add_neg, add_comm]

private lemma diagonal_rotation {e : ℂ} (he : e ≠ 0) (β : ℝ) :
    let x := ‖e‖ / 2 * sin β
    let y := ‖e‖ / 2 * cos β
    ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + y * Complex.I) = e/2 ∧
      Complex.exp ((θ : ℂ) * Complex.I) * (-(x : ℂ) + y * Complex.I) =
        e * Complex.exp ((β : ℂ) * Complex.I) ^ 2 / 2 := by
  let z := Complex.exp ((β : ℂ) * Complex.I)
  let u := (-Complex.I) * e * z / (‖e‖ : ℂ)
  have hn : (‖e‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr he)
  have nz : z ≠ 0 := Complex.exp_ne_zero _
  have hunit : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I,
      show ‖z‖ = 1 from Complex.norm_exp_ofReal_mul_I _, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), one_mul, mul_one, div_self (norm_ne_zero_iff.mpr he)]
  have hu := Complex.norm_mul_exp_arg_mul_I u
  rw [hunit, Complex.ofReal_one, one_mul] at hu
  have e₁ : ((‖e‖ / 2 * sin β : ℝ) : ℂ) + ((‖e‖ / 2 * cos β : ℝ) : ℂ) * Complex.I =
      (‖e‖ : ℂ) / 2 * Complex.I * z⁻¹ := by
    unfold z
    rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination (‖e‖ : ℂ) / 2 * (sin β : ℂ) * Complex.I_sq
  have e₂ : -((‖e‖ / 2 * sin β : ℝ) : ℂ) + ((‖e‖ / 2 * cos β : ℝ) : ℂ) * Complex.I =
      (‖e‖ : ℂ) / 2 * Complex.I * z := by
    unfold z
    rw [Complex.exp_ofReal_mul_I, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination -(‖e‖ : ℂ) / 2 * (sin β : ℂ) * Complex.I_sq
  have hprod : u * ((‖e‖ : ℂ) / 2 * Complex.I) = e * z / 2 := by
    unfold u
    field_simp
    linear_combination -Complex.I_sq
  refine ⟨u.arg, ?_, ?_⟩
  · rw [hu, e₁, ← mul_assoc, hprod]
    field_simp
  · rw [hu, e₂, ← mul_assoc, hprod]
    change e * z / 2 * z = e * z ^ 2 / 2
    ring

/-- At radius `R` strictly above all point norms of the normalized curve, a positive folded
intersection at `r` gives an axis-aligned rectangle with distinct opposite coordinates
and side ratio `tan (rπ/4)`. Some rotation puts all four vertices on the curve translated
by `v`. -/
theorem rotated_vertices {C : Curve} {R r : ℝ} (hR : ∀ z, ‖C.point z‖ < R)
    (hr : r ∈ (C.bands R).hits) (hpos : 0 < r) (v : ℂ) :
    ∃ (a b : ℝ × ℝ) (θ : ℝ), a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧
      |a.1 - b.1| / |a.2 - b.2| = tan (r * π / 4) ∧
      let E := fun p : ℝ × ℝ ↦ ContinuousLinearMap.rotation θ p ∈
        Set.range (fun z ↦ Complex.equivRealProdCLM (C.point z + v))
      E (a.1, a.2) ∧ E (b.1, a.2) ∧ E (b.1, b.2) ∧ E (a.1, b.2) := by
  obtain ⟨m, e, he, h₁,h₂,h₃,h₄⟩ := diagonals hR hr hpos v
  let β := r * π / 4
  let d := e * Complex.exp ((β : ℂ) * Complex.I) ^ 2
  let x := ‖e‖ / 2 * sin β
  let y := ‖e‖ / 2 * cos β
  have hb : 0 < β := by unfold β; positivity
  have hp : β < π/2 := by unfold β; nlinarith [hr.1.2,pi_pos]
  have hs := sin_pos_of_mem_Ioo (show β ∈ Ioo 0 π from ⟨hb,by linarith [pi_pos]⟩)
  have hc := cos_pos_of_mem_Ioo (show β ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hp⟩)
  have hn := norm_pos_iff.mpr he
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨θ, hθ, hθ'⟩ := diagonal_rotation he β
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let o := m / z
  have hm : z * o = m := mul_div_cancel₀ _ (Complex.exp_ne_zero _)
  have mem (a b : ℝ) (t : ℂ) (ht : t ∈ Set.range (fun w ↦ C.point w + v))
      (h : z * ((a : ℂ) + b * Complex.I) = t) :
      ContinuousLinearMap.rotation (-θ) (a,b) ∈
        Set.range (fun w ↦ Complex.equivRealProdCLM (C.point w + v)) := by
    obtain ⟨w, hw⟩ := ht
    refine ⟨w, ?_⟩
    change C.point w + v = t at hw
    change Complex.equivRealProdCLM (C.point w + v) = _
    rw [hw, ← h]
    have heq : Complex.equivRealProdCLM.symm (a,b) = (a : ℂ) + b * Complex.I :=
      Complex.equivRealProdCLM_symm_apply _
    rw [← heq]
    unfold z
    rw [← rotate, Complex.equivRealProdCLM.apply_symm_apply]
  have h₀ : (o.re : ℂ) + o.im * Complex.I = o := Complex.re_add_im _
  change z * ((x : ℂ) + y * Complex.I) = e/2 at hθ
  change z * (-(x : ℂ) + y * Complex.I) = d/2 at hθ'
  refine ⟨(o.re+x,o.im+y), (o.re-x,o.im-y), -θ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp; linarith
  · dsimp; linarith
  · change |o.re+x-(o.re-x)| / |o.im+y-(o.im-y)| = tan β
    rw [show o.re+x-(o.re-x) = 2*x by ring, show o.im+y-(o.im-y) = 2*y by ring,
      abs_of_pos (by positivity), abs_of_pos (by positivity), tan_eq_sin_div_cos]
    unfold x y
    field_simp
  · apply mem _ _ _ h₁
    push_cast
    linear_combination hm + hθ + z * h₀
  · apply mem _ _ (m + d/2) h₃
    push_cast
    linear_combination hm + hθ' + z * h₀
  · apply mem _ _ _ h₂
    push_cast
    linear_combination hm - hθ + z * h₀
  · apply mem _ _ (m - d/2) h₄
    push_cast
    linear_combination hm - hθ' + z * h₀

end MathlibExt.Geometry.InscribedRectangles
