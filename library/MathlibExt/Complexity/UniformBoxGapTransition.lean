/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **At a critical gap the best uniform density jumps between two distinct intervals.**
For $g>0$, the target density is identically $w$ on $[0,1]$, identically $1-w$ on
$[1+g,2+g]$, and zero elsewhere. For $1/2<w<3/4$, least integrated squared error
among all uniform intervals chooses the whole hull if $(2w-1)(2+g)<1$, and just
the heavier block if the inequality reverses. Exactly these two intervals tie at
equality; partly entering the light block cannot give another optimum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite probability sampling. The
least-squares interval fit to a separated two-component density is proved here. -/
theorem uniform_box_gap_transition (w g : ℝ) (hw : w ∈ Ioo (1 / 2 : ℝ) (3 / 4)) (pg : 0 < g) :
    let length := fun a b l h : ℝ => max 0 (min b h-max a l)
    let F := fun a b : ℝ =>
      (2*(w*length a b 0 1+(1-w)*length a b (1+g) (2+g))-1)/(b-a)
    let m := max (2*w-1) (1/(2+g))
    (∀ a b,a<b → F a b≤m ∧ (F a b=m ↔
      (a=0 ∧ b=1 ∧ 1≤(2*w-1)*(2+g)) ∨ (a=0 ∧ b=2+g ∧ (2*w-1)*(2+g)≤1))) ∧
      (∃ a b,a<b ∧ F a b=m) := by
  intro length F m; have heavy : 0<2*w-1 := by linarith only [hw.1]
  have endp : 0<2+g := by linarith only [pg]
  have pm : 0<m := lt_of_lt_of_le heavy (le_max_left ..)
  have bound : m<2*(1-w) := by
    apply max_lt <;> first | linarith only [hw.2] | apply (div_lt_iff₀ endp).mpr
    nlinarith only [hw.2,pg,mul_pos pg (show 0<2*(1-w) by linarith only [hw.2])]
  have big : m<2*w := by linarith only [bound,hw.1]
  have A : 2*w-1≤m := le_max_left ..; have B : 1≤m*(2+g) := (div_le_iff₀ endp).mp (le_max_right ..)
  have data a b l (hab : a<b) : 0≤length a b l (l+1) ∧ length a b l (l+1)≤1 ∧
      length a b l (l+1)≤b-a := by
    dsimp only [length]; refine ⟨le_max_left ..,?_⟩
    constructor <;> apply max_le <;>
      linarith only [hab,min_le_left b (l+1),min_le_right b (l+1),le_max_left a l,le_max_right a l]
  have one : F 0 1=2*w-1 := by simp [F,length,show 1≤1+g by linarith,show 1≤2+g by linarith]
  have both : F 0 (2+g)=1/(2+g) := by
    dsimp only [F,length]
    rw [min_eq_right (by linarith : 1≤2+g),min_self,max_self,
      max_eq_right (by linarith : 0≤1+g)]
    ring_nf; simp; ring
  have rule a b (hab : a<b) : F a b≤m ∧ (F a b=m →
      (a=0 ∧ b=1 ∧ 1≤(2*w-1)*(2+g)) ∨ (a=0 ∧ b=2+g ∧ (2*w-1)*(2+g)≤1)) := by
    let x := length a b 0 1; let y := length a b (1+g) (2+g)
    have hx : 0≤x ∧ x≤1 ∧ x≤b-a := by simpa [x] using data a b 0 hab
    have hy : 0≤y ∧ y≤1 ∧ y≤b-a := by simpa [y,show (1+g)+1=2+g by ring] using data a b (1+g) hab
    change (2*(w*x+(1-w)*y)-1)/(b-a)≤m ∧ ((2*(w*x+(1-w)*y)-1)/(b-a)=m → _)
    rw [div_le_iff₀ (sub_pos.mpr hab),div_eq_iff (sub_pos.mpr hab).ne']
    by_cases zero : y=0
    · rw [zero,mul_zero,add_zero]
      have cut := mul_nonneg (sub_nonneg.mpr hx.2.1) (sub_pos.mpr big).le
      have wide := mul_nonneg pm.le (sub_nonneg.mpr hx.2.2)
      refine ⟨by nlinarith only [cut,wide,A],?_⟩; intro eq
      have x1 : x=1 := by
        by_contra ne
        nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.2.1 ne)) (sub_pos.mpr big),
          eq,wide,A]
      rw [x1] at eq
      have bm : b-a=1 := by
        by_contra ne
        nlinarith only [mul_pos pm (sub_pos.mpr (lt_of_le_of_ne (x1 ▸ hx.2.2) (Ne.symm ne))),eq,A]
      have hit : min b 1-max a 0=1 := by dsimp [x,length] at x1; grind
      have ha : a=0 := by
        linarith only [hit,bm,min_le_right b 1,min_le_left b 1,le_max_right a 0,le_max_left a 0]
      exact Or.inl ⟨ha,by linarith only [ha,bm],by rw [bm,mul_one,mul_one] at eq; rwa [eq]⟩
    · by_cases xz : x=0
      · rw [xz,mul_zero,zero_add]
        have low := mul_le_mul_of_nonneg_left hy.2.1
          (show 0≤2*(1-w) by linarith only [hw.2])
        have high := mul_pos pm (sub_pos.mpr hab)
        have strict : 2*((1-w)*y)-1<m*(b-a) := by linarith only [hw.1,low,high]
        exact ⟨strict.le,fun e => (strict.ne e).elim⟩
      · have X : x=min b 1-max a 0 := by dsimp [x,length] at *; grind
        have Y : y=min b (2+g)-max a (1+g) := by dsimp [y,length] at *; grind
        have span : x+y+g≤b-a := by
          linarith only [X,Y,min_le_right b 1,min_le_left b (2+g),
            le_max_left a 0,le_max_right a (1+g)]
        have wx := mul_nonneg (sub_nonneg.mpr hx.2.1) (sub_pos.mpr big).le
        have wy := mul_nonneg (sub_nonneg.mpr hy.2.1) (sub_pos.mpr bound).le
        have ww := mul_nonneg pm.le (sub_nonneg.mpr span)
        refine ⟨by nlinarith only [wx,wy,ww,B],?_⟩; intro eq
        have x1 : x=1 := by
          by_contra ne
          nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.2.1 ne)) (sub_pos.mpr big),
            wy,ww,B,eq]
        have y1 : y=1 := by
          by_contra ne
          nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne hy.2.1 ne)) (sub_pos.mpr bound),
            wx,ww,B,eq]
        rw [x1,y1] at eq span
        have tight : b-a=2+g := by
          by_contra ne
          have d : 2+g<b-a := lt_of_le_of_ne (by linarith only [span]) (Ne.symm ne)
          nlinarith only [mul_pos pm (sub_pos.mpr d),B,eq]
        have ha : a=0 := by
          linarith only [X,Y,x1,y1,tight,min_le_right b 1,min_le_left b (2+g),
            le_max_left a 0,le_max_right a (1+g)]
        have hb : b=2+g := by linarith only [tight,ha]
        exact Or.inr ⟨ha,hb,by
          rw [tight] at eq; nlinarith only [mul_le_mul_of_nonneg_right A endp.le,eq]⟩
  refine ⟨?_,?_⟩
  · intro a b hab; refine ⟨(rule a b hab).1,(rule a b hab).2,?_⟩; rintro (⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩)
    · dsimp only [m]; rw [one,max_eq_left ((div_le_iff₀ endp).mpr z)]
    · dsimp only [m]; rw [both,max_eq_right ((le_div_iff₀ endp).mpr z)]
  · by_cases h : 1/(2+g)≤2*w-1
    · exact ⟨0,1,by norm_num,one.trans (max_eq_left h).symm⟩
    · exact ⟨0,2+g,endp,both.trans (max_eq_right (le_of_not_ge h)).symm⟩

end MathlibExt.Probability
