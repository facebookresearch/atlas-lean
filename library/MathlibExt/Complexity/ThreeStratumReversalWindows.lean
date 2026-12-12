/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Three positive binary strata can generate two prescribed disjoint reversal windows.**
Use the number of successes in two iid trials to select one of three binary-pair laws.
All three laws can have full support, positive covariance and distinct marginal pairs,
yet the pooled covariance can be negative exactly when the mixing bias lies between
two prescribed distances $0<u<v<1/2$ from one half. At the four window boundaries
it vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, considers independent bits at a common random
bias. The construction using two bits to select among three positive strata is proved here. -/
theorem three_stratum_reversal_windows (u v : ℝ) (pu : 0 < u) (uv : u < v) (vh : v < 1 / 2) :
    let mix := fun (w : Fin 3 → ℝ) (p : ℝ) => (1-p)^2*w 0+2*p*(1-p)*w 1+p^2*w 2
    let a := (![17/32,7/16,19/32] : Fin 3 → ℝ); let b := (![13/32,9/16,15/32] : Fin 3 → ℝ)
    ∃ J : Fin 3 → ℝ,(∀ i,0<J i ∧ J i<a i ∧ J i<b i ∧ a i+b i-1<J i ∧ a i*b i<J i) ∧
      Function.Injective (fun i => (a i,b i)) ∧
      (∀ p,mix J p-mix a p*mix b p=(((p-1/2)^2-u^2)*((p-1/2)^2-v^2))/16) ∧
      ∀ p∈Icc (0:ℝ) 1,(mix J p<mix a p*mix b p ↔ |p-1/2|∈Ioo u v) ∧
        (mix J p=mix a p*mix b p ↔ |p-1/2|=u ∨ |p-1/2|=v) := by
  intro mix a b; let c := u^2*v^2; let d := (u^2+v^2)/4
  let J := (![ (15/32)^2+(c-d)/16,(15/32)*(17/32)+(c+d)/16,(17/32)^2+(c-d)/16] : Fin 3 → ℝ)
  have u2 : u^2<1/4 := by
    nlinarith only [mul_pos (sub_pos.mpr (uv.trans vh)) (by linarith : 0<1/2+u)]
  have v2 : v^2<1/4 := by nlinarith only [mul_pos (sub_pos.mpr vh) (by linarith : 0<1/2+v)]
  have pc : 0<c := mul_pos (sq_pos_of_pos pu) (sq_pos_of_pos (pu.trans uv))
  have hc : c<1/16 := by
    dsimp only [c]; nlinarith only [mul_lt_mul_of_pos_right u2 (sq_pos_of_pos (pu.trans uv)),v2]
  have pd : 0<d := by dsimp only [d]; positivity
  have hd : d<1/8 := by dsimp only [d]; linarith
  have cov : 0<1/16+c-d := by
    dsimp only [c,d]; nlinarith only [mul_pos (sub_pos.mpr u2) (sub_pos.mpr v2)]
  have form p : mix J p-mix a p*mix b p=(((p-1/2)^2-u^2)*((p-1/2)^2-v^2))/16 := by
    norm_num [mix,J,a,b,c,d]; ring
  refine ⟨J,?_,?_,form,?_⟩
  · intro i; fin_cases i <;> norm_num [J,a,b] <;> (repeat' constructor) <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [a,b]
  · intro p hp; let x := |p-1/2|; have nn : 0≤x := abs_nonneg _
    have xx : x^2=(p-1/2)^2 := sq_abs _
    have e := form p; rw [←xx] at e
    have up : 0<x+u := by linarith
    have vp : 0<x+v := by linarith
    have factor : mix J p-mix a p*mix b p=((x-u)*(x-v))*((x+u)*(x+v)/16) := by rw [e]; ring
    have pos : 0<(x+u)*(x+v)/16 := by positivity
    have sgn (a : ℝ) : a*((x+u)*(x+v)/16)<0 ↔ a<0 := by
      constructor
      · intro h; by_contra! nn; exact (not_lt.mpr (mul_nonneg nn pos.le)) h
      · intro h; exact mul_neg_of_neg_of_pos h pos
    rw [←sub_neg,←sub_eq_zero,factor,sgn,mul_eq_zero,or_iff_left pos.ne',
      mul_eq_zero,sub_eq_zero,sub_eq_zero,mul_neg_iff]
    change ((_ ∨ _) ↔ u<x ∧ x<v) ∧ _; constructor
    · constructor
      · rintro (⟨l,h⟩|⟨l,h⟩) <;> constructor <;> linarith
      · rintro ⟨l,h⟩; exact Or.inl ⟨sub_pos.mpr l,sub_neg.mpr h⟩
    · rfl

end MathlibExt.Probability
