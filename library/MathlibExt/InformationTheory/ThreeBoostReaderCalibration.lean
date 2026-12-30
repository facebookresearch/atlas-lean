/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Three odds boosts calibrate a binary reader; the best middle boost balances response gaps.**
Multiplying positive latent odds $r$ by $x>0$ gives positive-class probability $p_x=xr/(1+xr)$.
A reader has false-positive probability $b$ and positive gain $g$, giving mean $b+gp_x$.
With three known boosts $l<m<h$, the ratio of the two consecutive secant slopes is
$(1+hr)/(1+lr)$, independent of $m$, so all three unknown parameters are identifiable.
For equal measurement precision in the three means, the absolute Jacobian determinant
is maximized uniquely at $m=(l+h+2rlh)/(2+r(l+h))$. The best middle response is halfway
between the endpoint responses, not generally the response at the arithmetic midpoint boost.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.11, p. 331, relates a binary classifier to a likelihood ratio.
Proved here: three-level calibration and local determinant design with unknown offset and gain.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_boost_reader_calibration (l m h r g b : ℝ) (lp : 0 < l) (lm : l < m)
    (mh : m < h) (rp : 0 < r) (gp : 0 < g) :
    let P := fun r x : ℝ => r*x/(1+r*x); let Y := fun r g b x : ℝ => b+g*P r x
    let S := fun u v : ℝ => (Y r g b v-Y r g b u)/(v-u); let C := S l m/S m h
    let M := (l+h+2*r*l*h)/(2+r*(l+h)); let d := fun x : ℝ => g*x/(1+r*x)^2
    let J := fun x : ℝ => (P r x-P r l)*(d h-d l)-(P r h-P r l)*(d x-d l)
    C=(1+h*r)/(1+l*r) ∧ (C-1)/(h-C*l)=r ∧
      (∀ R G B : ℝ,0<R → 0<G → (Y R G B l=Y r g b l ∧ Y R G B m=Y r g b m ∧
        Y R G B h=Y r g b h ↔ R=r ∧ G=g ∧ B=b)) ∧
      M∈Set.Ioo l h ∧ P r M=(P r l+P r h)/2 ∧
      ∀ x∈Set.Icc l h,|J M|-|J x|=g/r*(P r h-P r l)*(P r x-P r M)^2 ∧
        (|J M|=|J x| ↔ x=M) := by
  intro P Y S C M d J
  have mp := lp.trans lm; have hp := mp.trans mh; have lh := lm.trans mh
  have diff R x y (R₀ : 0<R) (xp : 0<x) (yp : 0<y) : P R y-P R x=R*(y-x)/((1+R*x)*(1+R*y)) := by
    dsimp only [P]; field_simp; ring
  have sec R G B x y (R₀ : 0<R) (xp : 0<x) (xy : x<y) :
      (Y R G B y-Y R G B x)/(y-x)=G*R/((1+R*x)*(1+R*y)) := by
    have yp := xp.trans xy; dsimp only [Y,P]; field_simp [(sub_pos.mpr xy).ne']; ring
  have rat R G B (R₀ : 0<R) (G₀ : 0<G) :
      ((Y R G B m-Y R G B l)/(m-l))/((Y R G B h-Y R G B m)/(h-m))=(1+h*R)/(1+l*R) := by
    rw [sec _ _ _ _ _ R₀ lp lm,sec _ _ _ _ _ R₀ mp mh]; field_simp
  have c : C=(1+h*r)/(1+l*r) := rat _ _ _ rp gp
  have inverse : (C-1)/(h-C*l)=r := by
    rw [c]
    have t : h-(1+h*r)/(1+l*r)*l=(h-l)/(1+l*r) := by field_simp; ring
    rw [t]; field_simp [(sub_pos.mpr lh).ne']; ring
  have left : l<M := (lt_div_iff₀ (by positivity)).mpr
    (by nlinarith only [lh,mul_pos (mul_pos rp lp) (sub_pos.mpr lh)])
  have right : M<h := (div_lt_iff₀ (by positivity)).mpr
    (by nlinarith only [lh,mul_pos (mul_pos rp hp) (sub_pos.mpr lh)])
  have posM := lp.trans left
  have half : P r M=(P r l+P r h)/2 := by dsimp only [P,M]; field_simp; ring
  have mono x y (xp : 0<x) (xy : x<y) : P r x<P r y := by
    apply sub_pos.mp; rw [diff _ _ _ rp xp (xp.trans xy)]
    have yp := xp.trans xy; have d := sub_pos.mpr xy; positivity
  have dens x (xp : 0<x) : d x=g/r*P r x*(1-P r x) := by dsimp only [d,P]; field_simp; ring
  have det x (hx : x∈Set.Icc l h) : |J x|=g/r*(P r h-P r l)*(P r x-P r l)*(P r h-P r x) := by
    have xp := lp.trans_le hx.1
    have law : J x= -(g/r*(P r h-P r l)*(P r x-P r l)*(P r h-P r x)) := by
      dsimp only [J]; rw [dens _ hp,dens _ lp,dens _ xp]; ring
    have lo : P r l≤P r x := by
      rcases hx.1.lt_or_eq with z|z
      · exact (mono _ _ lp z).le
      · rw [z]
    have hi : P r x≤P r h := by
      rcases hx.2.lt_or_eq with z|z
      · exact (mono _ _ xp z).le
      · rw [z]
    rw [law,abs_neg,abs_of_nonneg]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_pos gp rp).le
      (sub_nonneg.mpr (mono _ _ lp lh).le)) (sub_nonneg.mpr lo)) (sub_nonneg.mpr hi)
  refine ⟨c,inverse,?_,⟨left,right⟩,half,?_⟩
  · intro R G B R₀ G₀; constructor
    · rintro ⟨el,em,eh⟩; have z := rat R G B R₀ G₀; rw [el,em,eh] at z
      change C=_ at z; rw [c] at z; field_simp at z
      have er : R=r := by apply (mul_left_cancel₀ (sub_pos.mpr lh).ne'); linarith only [z]
      subst R; have gain := sub_pos.mpr (mono _ _ lp lm); dsimp only [Y] at el em
      have eg : G=g := by apply (mul_right_cancel₀ gain.ne'); linarith only [el,em]
      subst G; exact ⟨rfl,rfl,by linarith only [el]⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩
  · intro x hx; have xp := lp.trans_le hx.1
    have gap : |J M|-|J x|=g/r*(P r h-P r l)*(P r x-P r M)^2 := by
      rw [det _ ⟨left.le,right.le⟩,det _ hx,half]; ring
    refine ⟨gap,⟨?_,?_⟩⟩
    · intro e; rw [e,sub_self] at gap
      have pp := mul_pos (div_pos gp rp) (sub_pos.mpr (mono _ _ lp lh))
      have xz := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp gap.symm).resolve_left pp.ne'))
      rcases lt_trichotomy x M with a|a|a
      · exact ((mono _ _ xp a).ne xz).elim
      · exact a
      · exact ((mono _ _ posM a).ne' xz).elim
    · rintro rfl; rfl

end InformationTheory
