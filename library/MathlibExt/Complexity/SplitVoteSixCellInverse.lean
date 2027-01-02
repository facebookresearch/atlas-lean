/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Three reader error odds and latent bias are visible among split votes alone.**
Each reader independently flips the true sign with fixed positive error odds $a,b,c$ below one,
independently of that sign. Write $h\in(0,1)$ for the latent sign mean. Retain only nonunanimous
panels. The dissenter identity and majority sign give two cells per reader. Their conditional sums
and differences (majority-plus minus majority-minus) identify all four parameters when the first
two odds differ. Neither the rejection frequency nor the unanimous orientations are needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, uses Boolean functions as two-alternative voting
rules. The conditional split-panel calibration is proved here. -/
theorem split_vote_six_cell_inverse (a b c h : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) (ph : h ∈ Ioo (0 : ℝ) 1) (ab : a ≠ b) :
    let Z := a+b+c+a*b+a*c+b*c
    let S := fun x y : ℝ => (x+y)/Z; let D := fun x y : ℝ => h*(x-y)/Z
    let s := S a (b*c); let t := S b (a*c); let u := S c (a*b)
    let d := D a (b*c); let e := D b (a*c); let f := D c (a*b)
    let g := sqrt ((d^2-e^2)/(s^2-t^2))
    s≠t ∧ g=h ∧ (t-e/g)/(u+f/g)=a ∧ (s-d/g)/(u+f/g)=b ∧ (s-d/g)/(t+e/g)=c := by
  intro Z S D s t u d e f g
  have pa := ha.1; have pb := hb.1; have pc := hc.1; have hp := ph.1
  have pz : 0<Z := by dsimp only [Z]; positivity
  have ps : 0<s := div_pos (by positivity) pz; have pt : 0<t := div_pos (by positivity) pz
  have diff : s≠t := by
    intro eq; have same := (div_left_inj₀ pz.ne').mp eq
    exact (mul_ne_zero (sub_ne_zero.mpr ab) (sub_pos.mpr hc.2).ne')
      (show (a-b)*(1-c)=0 by linarith only [same])
  have den : s^2-t^2≠0 := by
    rw [sq_sub_sq]; exact mul_ne_zero (add_pos ps pt).ne' (sub_ne_zero.mpr diff)
  have rate : g=h := by
    dsimp only [g]; rw [show (d^2-e^2)/(s^2-t^2)=h^2 by
      apply (div_eq_iff den).mpr; dsimp only [d,e,s,t,S,D]; field_simp; ring,sqrt_sq hp.le]
  have plus x y : S x y+D x y/h=2*x/Z := by dsimp only [S,D]; field_simp; ring
  have minus x y : S x y-D x y/h=2*y/Z := by dsimp only [S,D]; field_simp; ring
  refine ⟨diff,rate,?_,?_,?_⟩ <;> rw [rate]
  · change (S b (a*c)-D b (a*c)/h)/(S c (a*b)+D c (a*b)/h)=a
    rw [plus,minus]; field_simp
  · change (S a (b*c)-D a (b*c)/h)/(S c (a*b)+D c (a*b)/h)=b
    rw [plus,minus]; field_simp
  · change (S a (b*c)-D a (b*c)/h)/(S b (a*c)+D b (a*c)/h)=c
    rw [plus,minus]; field_simp

end MathlibExt.Probability
