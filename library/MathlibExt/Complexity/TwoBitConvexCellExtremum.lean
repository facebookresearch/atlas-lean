/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Nesting the minority events maximizes every sum of a convex function over the four cell
masses.**
For two binary variables name the minority value in each, with probabilities $0<p\le q<1/2$.
Their simultaneous minority mass $x$ ranges from zero to $p$. The four masses are $x,p-x$,
$q-x,1-p-q+x$. For every real convex function, the sum of that function over the four cells
is maximized at $x=p$. For every strictly convex function this maximizer is unique; this
includes ties in the marginal biases but excludes a fair bit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, describes finite cube expectations via a density. The
convex cell-score extremum under two fixed marginal biases is proved here. -/
theorem two_bit_convex_cell_extremum (p q : ℝ) (hp : 0 < p) (pq : p ≤ q) (hq : q < 1 / 2) :
    let F := fun (f : ℝ → ℝ) x => f x+f (p-x)+f (q-x)+f (1-p-q+x)
    (∀ x : ℝ,(0≤x ∧ 0≤p-x ∧ 0≤q-x ∧ 0≤1-p-q+x) ↔ x∈Icc 0 p) ∧
    (∀ f,ConvexOn ℝ univ f → ∀ x∈Icc (0:ℝ) p,F f x≤F f p) ∧
      ∀ f,StrictConvexOn ℝ univ f → ∀ x∈Icc (0:ℝ) p,(F f x=F f p ↔ x=p) := by
  intro F
  let a := q-p; let b := 1-q
  have aq : a<q := sub_lt_self _ hp
  have qb : q<b := by dsimp only [b]; linarith
  let t := (q-a)/(b-a)
  have ht : 0<t := div_pos (sub_pos.mpr aq) (sub_pos.mpr (aq.trans qb))
  have h1 : t<1 := (div_lt_one (sub_pos.mpr (aq.trans qb))).mpr (sub_lt_sub_right qb _)
  have e : t*(b-a)=q-a := div_mul_cancel₀ _ (sub_pos.mpr (aq.trans qb)).ne'
  have l : (1-t)*a+t*b=q := by linarith only [e]
  have r : t*a+(1-t)*b=1-p-q := by dsimp only [a,b] at e ⊢; linarith only [e]
  have ends (f : ℝ → ℝ) (cv : ConvexOn ℝ univ f) : F f 0≤F f p := by
    have u := cv.2 (show a∈univ from trivial) (show b∈univ from trivial)
      (sub_nonneg.mpr h1.le) ht.le (show 1-t+t=1 by ring)
    have v := cv.2 (show a∈univ from trivial) (show b∈univ from trivial)
      ht.le (sub_nonneg.mpr h1.le) (show t+(1-t)=1 by ring)
    simp only [smul_eq_mul,l,r] at u v; dsimp only [F]
    simp only [sub_self,sub_zero,add_zero,show 1-p-q+p=1-q by ring]
    change _≤_+f a+f b; linarith only [u,v]
  have chord f (cv : ConvexOn ℝ univ f) x (hx : x∈Icc (0:ℝ) p) :
      F f x≤(1-x/p)*F f 0+(x/p)*F f p := by
    let s := x/p; have ps : 0≤s := div_nonneg hx.1 hp.le
    have s1 : s≤1 := (div_le_one hp).mpr hx.2
    have sp : s*p=x := div_mul_cancel₀ _ hp.ne'
    have term (c d : ℝ) : f (c+d*x)≤(1-s)*f c+s*f (c+d*p) := by
      have h := cv.2 (show c∈univ from trivial) (show c+d*p∈univ from trivial)
        (sub_nonneg.mpr s1) ps (show 1-s+s=1 by ring)
      simp only [smul_eq_mul] at h
      rwa [show (1-s)*c+s*(c+d*p)=c+d*x by linear_combination d*sp] at h
    have e1 := term 0 1; have e2 := term p (-1); have e3 := term q (-1)
    have e4 := term (1-p-q) 1; dsimp only [F,s] at *
    simp only [zero_add,one_mul,neg_one_mul,←sub_eq_add_neg,sub_zero,add_zero] at *
    linarith only [e1,e2,e3,e4]
  refine ⟨?_,?_⟩
  · intro x; constructor
    · rintro ⟨h,g,_,_⟩; exact ⟨h,by linarith⟩
    · rintro ⟨h,g⟩; exact ⟨h,sub_nonneg.mpr g,sub_nonneg.mpr (g.trans pq),by linarith⟩
  constructor
  · intro f cv x hx; have h := chord f cv x hx
    have nn := sub_nonneg.mpr ((div_le_one hp).mpr hx.2)
    linarith only [h,mul_le_mul_of_nonneg_left (ends f cv) nn]
  · intro f cv x hx; refine ⟨?_,fun eq => eq ▸ rfl⟩; intro eq; by_contra ne
    have u := cv.2 (show a∈univ from trivial) (show b∈univ from trivial) (aq.trans qb).ne
      (sub_pos.mpr h1) ht (show 1-t+t=1 by ring)
    have v := cv.convexOn.2 (show a∈univ from trivial) (show b∈univ from trivial)
      ht.le (sub_nonneg.mpr h1.le) (show t+(1-t)=1 by ring)
    simp only [smul_eq_mul,l,r] at u v
    have less : F f 0<F f p := by
      dsimp only [F]; simp only [sub_self,sub_zero,add_zero,show 1-p-q+p=1-q by ring]
      change _<_+f a+f b; linarith only [u,v]
    have pos := sub_pos.mpr ((div_lt_one hp).mpr (hx.2.lt_of_ne ne))
    have h := chord f cv.convexOn x hx; rw [eq] at h
    linarith only [h,mul_lt_mul_of_pos_left less pos]

end MathlibExt.Probability
