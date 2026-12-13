/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Set
open scoped BigOperators

private theorem threeLogSites (h v d k x y z : ℝ) (ph : 0 < h) (px : 0 < x) (xy : x < y)
    (yz : y < z) (left : 0 < h * x + v) :
    let F := fun t => log (h*t+v)-log t-d*t
    F x=k → F y=k → F z=k → v=0 := by
  intro F ex ey ez
  have pos t (ht : x≤t) : 0<h*t+v := by linarith only [left,mul_le_mul_of_nonneg_left ht ph.le]
  have df t (ht : x≤t) : HasDerivAt F (h/(h*t+v)-1/t-d) t := by
    have a : HasDerivAt (fun t : ℝ => h*t+v) h t := by
      simpa using ((hasDerivAt_id t).const_mul h).add_const v
    have l := a.log (pos t ht).ne'; have r := Real.hasDerivAt_log (px.trans_le ht).ne'
    convert (l.sub r).sub ((hasDerivAt_id t).const_mul d) using 1
    · rfl
    · simp [div_eq_mul_inv]
  have cont : ContinuousOn F (Ici x) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  obtain ⟨i,hi,di⟩ := exists_deriv_eq_zero xy (cont.mono (fun _ mem => mem.1)) (ex.trans ey.symm)
  obtain ⟨j,hj,dj⟩ := exists_deriv_eq_zero yz
    (cont.mono (fun _ mem => xy.le.trans mem.1)) (ey.trans ez.symm)
  have ij := hi.2.trans hj.1; have pi := px.trans hi.1; have pj := pi.trans ij
  have xj := hi.1.trans ij; rw [(df i hi.1.le).deriv] at di; rw [(df j xj.le).deriv] at dj
  have eq t (pt : 0<t) (ht : x≤t) (zero : h/(h*t+v)-1/t-d=0) : d*(t*(h*t+v))= -v := by
    field_simp [(pos t ht).ne',pt.ne'] at zero; linear_combination -zero
  have u := eq i pi hi.1.le di; have w := eq j pj xj.le dj
  have up : i*(h*i+v)<j*(h*j+v) :=
    (mul_lt_mul_of_pos_right ij (pos i hi.1.le)).trans_le (mul_le_mul_of_nonneg_left (by
      linarith only [mul_lt_mul_of_pos_left ij ph]) pj.le)
  have zero : d*(j*(h*j+v)-i*(h*i+v))=0 := by linear_combination w-u
  have dd := (mul_eq_zero.mp zero).resolve_right (sub_pos.mpr up).ne'
  rw [dd,zero_mul] at u; linarith

/-- **Two exact population singleton-label distributions identify both unknown exposure times.**
At exposure $s$, a label with abundance $p_i$ has Poisson mean $sp_i$. The reported values
are the marginal singleton probabilities normalized over labels, hence proportional to
$p_i e^{-sp_i}$, not finite observed counts. For a positive unit-sum profile on finitely many labels
with at least three distinct abundances, two ordered positive exposures give enough information to
recover the profile and both times. No relative exposure multiplier is supplied.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), pp. 37–38, asks about equal labels in two independent
draws from a cube density. The two-exposure singleton histogram inverse is proved here. -/
theorem unknown_singleton_exposures {I : Type*} [Fintype I] (p : I → ℝ) (i j k : I)
    (pp : ∀ l, 0 < p l) (unit : ∑ l, p l = 1) (ij : p i < p j) (jk : p j < p k)
    (s t : ℝ) (st : s < t) :
    let R := fun (p : I → ℝ) (s : ℝ) i => p i*exp (-s*p i)
    let Y := fun p s i => R p s i/(∑ l,R p s l)
    ∀ q : I → ℝ,(∀ l,0<q l) → (∑ l,q l)=1 → ∀ S T,S<T →
      ((Y q S=Y p s ∧ Y q T=Y p t) ↔ q=p ∧ S=s ∧ T=t) := by
  classical
  intro R Y q pq norm S T sT
  have line (a b : I → ℝ) (u v : ℝ) (pa : ∀ l,0<a l) (pb : ∀ l,0<b l) (same : Y a u=Y b v) :
      ∃ d,∀ l,log (a l)-u*a l-(log (b l)-v*b l)=d := by
    have pos (a : I → ℝ) (u : ℝ) (pa : ∀ l,0<a l) : 0<∑ l,R a u l :=
      sum_pos (fun l _ => mul_pos (pa l) (exp_pos _)) ⟨i,mem_univ _⟩
    refine ⟨log (∑ l,R a u l)-log (∑ l,R b v l),fun l => ?_⟩
    have h := congrArg log (congrFun same l); change log (R a u l/_)=log (R b v l/_) at h
    have prod a u (pa : 0<a) : log (a*exp (-u*a))=log a-u*a := by
      rw [log_mul pa.ne' (exp_pos _).ne',log_exp]; ring
    rw [log_div (mul_pos (pa l) (exp_pos _)).ne' (pos _ _ pa).ne',
      log_div (mul_pos (pb l) (exp_pos _)).ne' (pos _ _ pb).ne'] at h
    change log (a l*exp (-u*a l))-_ = log (b l*exp (-v*b l))-_ at h
    rw [prod _ _ (pa l),prod _ _ (pb l)] at h; linarith only [h]
  constructor
  · rintro ⟨l,r⟩; obtain ⟨a,first⟩ := line _ _ _ _ pq pp l; obtain ⟨b,last⟩ := line _ _ _ _ pq pp r
    let h := (t-s)/(T-S); let v := (a-b)/(T-S)
    have ph : 0<h := div_pos (sub_pos.mpr st) (sub_pos.mpr sT)
    have aff l : q l=h*p l+v := by
      dsimp only [h,v]; field_simp [(sub_pos.mpr sT).ne']; linear_combination first l-last l
    let d := S*h-s; let c := a+S*v
    have tangent l : log (h*p l+v)-log (p l)-d*p l=c := by
      rw [←aff l]; dsimp only [c,d]; linear_combination first l+S*aff l
    have zero := threeLogSites h v d c _ _ _ ph (pp i) ij jk (aff i ▸ pq i)
      (tangent i) (tangent j) (tangent k)
    have scaled l : q l=h*p l := by rw [aff,zero,add_zero]
    have mass := sum_congr (s₁ := univ) rfl (fun l _ => scaled l)
    rw [←mul_sum,norm,unit,mul_one] at mass
    have qp : q=p := funext fun l => by rw [scaled,←mass,one_mul]
    have si := first i; have sj := first j; rw [qp] at si sj
    have ss : S=s := by apply mul_right_cancel₀ (sub_ne_zero.mpr ij.ne'); linear_combination si-sj
    have tt : T=t := by
      dsimp only [h] at mass; field_simp [(sub_pos.mpr sT).ne'] at mass; linarith only [mass,ss]
    exact ⟨qp,ss,tt⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability
