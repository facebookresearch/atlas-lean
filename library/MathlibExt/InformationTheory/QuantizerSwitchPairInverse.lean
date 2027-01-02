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
open Set

/-- **Two switch settings of a three-site quantizer identify its anchor mass and gap ratio.**
A scalar source has three ordered levels. Hold the left mass $a$ fixed in $(0,1)$ and give
the right level a fraction $0<t<1$ of the remaining mass, the rest going to the middle.
Compare the two contiguous binary cuts under squared error, each using its two conditional means.
Let $k>0$ be the squared left spacing divided by the squared right spacing; measure loss in
units of the squared right spacing. Prescribe distinct tie settings $0<x<y<1$. A physical
source has both ties if and only if $x+y>1$. Then both $a$ and $k$ are unique:
$a=1-1/(x+y)$ and $k=xy/(x+y-1)$. Pooling the left two levels wins strictly for
$x<t<y$ and loses strictly for $0<t<x$ or $y<t<1$. No numerical loss or reconstruction
height is read.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1, pp. 477–479, discusses scalar quantizers and squared error.
Proved here: the realizable switch pairs and inverse calibration from binary cut choices.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem quantizer_switch_pair_inverse (x y : ℝ) (design : 0 < x ∧ x < y ∧ y < 1) :
    let L := fun a k t : ℝ => let m := (1-a)*(1-t); k*a*m/(a+m)
    let R := fun a t : ℝ => let m := (1-a)*(1-t); let c := (1-a)*t; c*m/(c+m)
    let fit := fun a k => a∈Ioo (0:ℝ) 1 ∧ 0<k ∧ L a k x=R a x ∧ L a k y=R a y
    ((∃ a k,fit a k) ↔ 1<x+y) ∧ ∀ a k,fit a k →
      a=1-1/(x+y) ∧ k=x*y/(x+y-1) ∧ ∀ t∈Ioo (0:ℝ) 1,
        (L a k t<R a t ↔ t∈Ioo x y) ∧ (L a k t=R a t ↔ t=x ∨ t=y) := by
  intro L R fit; obtain ⟨xp,xy,yu⟩ := design
  have xs : x∈Ioo (0:ℝ) 1 := ⟨xp,xy.trans yu⟩; have ys : y∈Ioo (0:ℝ) 1 := ⟨xp.trans xy,yu⟩
  let Q := fun a k t : ℝ => (1-a)*t^2-t+k*a
  have sign a k t (ai : a∈Ioo (0:ℝ) 1) (ti : t∈Ioo (0:ℝ) 1) :
      (L a k t=R a t ↔ Q a k t=0) ∧ (L a k t<R a t ↔ Q a k t<0) := by
    let m:=(1-a)*(1-t); have mp : 0<m := mul_pos (sub_pos.mpr ai.2) (sub_pos.mpr ti.2)
    have den : 0<a+m := add_pos ai.1 mp
    have rr : R a t=t*m := by
      dsimp only [R]; change (1-a)*t*m/((1-a)*t+m)=t*m
      apply (div_eq_iff (add_pos (mul_pos (sub_pos.mpr ai.2) ti.1) mp).ne').mpr
      dsimp only [m]; ring
    have e : (L a k t-R a t)*(a+m)=m*Q a k t := by
      rw [rr]; dsimp only [L]; change (k*a*m/(a+m)-t*m)*(a+m)=_
      field_simp [den.ne']; dsimp only [Q,m]; ring
    constructor <;> constructor <;> intro h
    · rw [h,sub_self,zero_mul] at e; exact (mul_eq_zero.mp e.symm).resolve_left mp.ne'
    · rw [h,mul_zero] at e; exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right den.ne')
    · exact neg_of_mul_neg_right (e ▸ mul_neg_of_neg_of_pos (sub_neg.mpr h) den) mp.le
    · exact sub_neg.mp (neg_of_mul_neg_left (e.symm ▸ mul_neg_of_pos_of_neg mp h) den.le)
  have factor a k (h : fit a k) : (1-a)*(x+y)=1 ∧ k*a=(1-a)*x*y := by
    have ex := (sign _ _ _ h.1 xs).1.mp h.2.2.1; have ey := (sign _ _ _ h.1 ys).1.mp h.2.2.2
    dsimp only [Q] at ex ey; have sum : (1-a)*(x+y)=1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr xy.ne); linear_combination ex-ey
    exact ⟨sum,by linear_combination ex-x*sum⟩
  constructor
  · constructor
    · rintro ⟨a,k,h⟩; have e:=(factor a k h).1
      nlinarith only [e,mul_pos h.1.1 (add_pos xp ys.1)]
    · intro sum; let a:=1-1/(x+y); let k:=x*y/(x+y-1); have sp:=add_pos xp ys.1
      have ai : a∈Ioo (0:ℝ) 1 := by
        dsimp only [a]
        exact ⟨sub_pos.mpr ((div_lt_one sp).mpr sum),by linarith only [one_div_pos.mpr sp]⟩
      have kp : 0<k := div_pos (mul_pos xp ys.1) (sub_pos.mpr sum)
      have eq : ∀ t,Q a k t=(t-x)*(t-y)/(x+y) := by
        intro t; dsimp only [Q,a,k]; field_simp [sp.ne',(sub_pos.mpr sum).ne']; ring
      refine ⟨a,k,ai,kp,(sign _ _ _ ai xs).1.mpr ?_,(sign _ _ _ ai ys).1.mpr ?_⟩ <;> simp [eq]
  · intro a k h; obtain ⟨s,p⟩ := factor a k h; have sp:=add_pos xp ys.1
    have sum : 1<x+y := by nlinarith only [s,mul_pos h.1.1 sp]
    have ac : a=1-1/(x+y) := by field_simp [sp.ne']; linear_combination -s
    have kc : k=x*y/(x+y-1) := by
      apply (eq_div_iff (sub_pos.mpr sum).ne').mpr
      linear_combination (x+y)*p+(k+x*y)*s
    refine ⟨ac,kc,?_⟩; intro t ti
    have e : Q a k t=(1-a)*(t-x)*(t-y) := by dsimp only [Q]; linear_combination p+t*s
    rw [(sign _ _ _ h.1 ti).2,(sign _ _ _ h.1 ti).1,e,mul_assoc]
    have ap := sub_pos.mpr h.1.2; constructor
    · constructor
      · intro r; have f:=neg_of_mul_neg_right r ap.le; rcases mul_neg_iff.mp f with z|z
        · exact ⟨sub_pos.mp z.1,sub_neg.mp z.2⟩
        · exfalso; linarith only [z.1,z.2,xy]
      · intro z
        exact mul_neg_of_pos_of_neg ap (mul_neg_of_pos_of_neg (sub_pos.mpr z.1) (sub_neg.mpr z.2))
    · rw [mul_eq_zero]; simp [ap.ne',mul_eq_zero,sub_eq_zero]

end InformationTheory
