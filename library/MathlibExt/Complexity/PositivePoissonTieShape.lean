/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Three positive tie cells calibrate common shocks, but not private Poisson asymmetry.**
Let $X,Y,Z$ be mutually independent Poisson counts with positive rates $a,b,c$. Observe $X+Z,Y+Z$
conditional on a positive tie. Write $p=ab$ for the product of the private rates; $c$ is the
common rate. Ratios of tie bins two and three to bin one fit a unique positive $(p,c)$ iff the
second ratio divided by the square of the first is strictly between $4/9$ and $2/3$, and the first
is positive. Near the pure-shock limit the shape contrast loses quadratic resolution. The separate
private rates do not enter these reads.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses independent product sampling. The inverse
from positive equal-count cells is proved here. -/
theorem positive_poisson_tie_shape :
    let r := fun p c : ℝ => ((c^2/2+c*p+p^2/4)/(p+c),
      (c^3/6+c^2*p/2+c*p^2/4+p^3/36)/(p+c))
    let f := fun x : ℝ => (4/9)*(6-9*x^2+4*x^3)/(2-x^2)^2
    (∀ p c : ℝ,0<p → 0<c → 0<(r p c).1 ∧ (r p c).2/(r p c).1^2∈Ioo (4/9:ℝ) (2/3)) ∧
      (∀ u v : ℝ,0<u ∧ v/u^2∈Ioo (4/9:ℝ) (2/3) →
        ∃! t : ℝ × ℝ,0<t.1 ∧ 0<t.2 ∧ r t.1 t.2=(u,v)) ∧
      ∃ q : ℝ → ℝ,ContinuousAt q 0 ∧ q 0=1/3 ∧
        ∀ x∈Icc (0:ℝ) 1,2/3-f x=x^2*q x := by
  intro r f; have den x (hx : x∈Icc (0:ℝ) 1) : 0<2-x^2 := by
    nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2),hx.2]
  have cont : ContinuousOn f (Icc (0:ℝ) 1) := by
    intro x hx; dsimp only [f]; fun_prop (disch := exact (pow_pos (den x hx) 2).ne')
  have anti : StrictAntiOn f (Icc (0:ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont; intro x hx; rw [interior_Icc] at hx
    have d := den _ ⟨hx.1.le,hx.2.le⟩
    have num := (((((hasDerivAt_pow 2 x).const_mul 9).const_sub 6).add
      ((hasDerivAt_pow 3 x).const_mul 4)).const_mul (4/9))
    have bot := (hasDerivAt_pow 2 (2-x^2)).comp x ((hasDerivAt_pow 2 x).const_sub 2)
    have e : deriv f x= -(8/9*x*(1+3*(1-x)^2+2*(1-x)^3))/(2-x^2)^3 := by
      rw [show deriv f x=_ from (num.div bot (pow_pos d 2).ne').deriv]
      dsimp only [Function.comp_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]
      field_simp [d.ne']; ring
    rw [e]; apply div_neg_of_neg_of_pos _ (pow_pos d 3)
    apply neg_neg_of_pos; have := hx.1; have := sub_pos.mpr hx.2; positivity
  have f0 : f 0=2/3 := by norm_num [f]
  have f1 : f 1=4/9 := by norm_num [f]
  have eq (p c : ℝ) (pp : 0<p) (pc : 0<c) :
      let s := p+c; let x := p/s
      x∈Ioo (0:ℝ) 1 ∧ (r p c).1=s*(2-x^2)/4 ∧ (r p c).2=f x*((r p c).1)^2 := by
    intro s x; have ps := add_pos pp pc
    have box : x∈Ioo (0:ℝ) 1 := ⟨div_pos pp ps,(div_lt_one ps).mpr (by linarith)⟩
    have d := den x ⟨box.1.le,box.2.le⟩
    have id : p=x*s := (div_mul_cancel₀ _ ps.ne').symm
    have id' : c=(1-x)*s := by change c=(1-x)*(p+c); linarith only [id]
    have rr : r p c=(s*(2-x^2)/4,s^2*(6-9*x^2+4*x^3)/36) := by
      dsimp only [r]; change (_/s,_/s)=_; ext <;> apply (div_eq_iff ps.ne').mpr
      all_goals rw [id,id']; ring
    rw [rr]; refine ⟨box,rfl,?_⟩; dsimp only [f]; field_simp [d.ne']; ring
  have necessary p c (pp : 0<p) (pc : 0<c) :
      0<(r p c).1 ∧ (r p c).2/(r p c).1^2∈Ioo (4/9:ℝ) (2/3) := by
    obtain ⟨x,l,t⟩ := eq _ _ pp pc; have box := Ioo_subset_Icc_self x
    have d := den _ box; have pos : 0<(r p c).1 := l ▸ (by positivity)
    rw [t,mul_div_cancel_right₀ _ (pow_ne_zero _ pos.ne')]; refine ⟨pos,?_,?_⟩
    · rw [←f1]; exact anti box (by simp) x.2
    · rw [←f0]; exact anti (by simp) box x.1
  refine ⟨necessary,?_,?_⟩
  · rintro u v ⟨pu,range⟩
    obtain ⟨x,hx,hit⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) cont
      (show v/u^2∈Icc (f 1) (f 0) by rw [f0,f1]; exact ⟨range.1.le,range.2.le⟩)
    have ox : x∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (by
      rintro rfl; linarith only [hit,f0,range.2]),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith only [hit,f1,range.1])⟩
    let s := 4*u/(2-x^2); have ps : 0<s := div_pos (by positivity) (den x hx)
    let p := x*s; let c := (1-x)*s; have pp : 0<p := mul_pos ox.1 ps
    have pc : 0<c := mul_pos (sub_pos.mpr ox.2) ps
    have get P C (pP : 0<P) (pC : 0<C) : r P C=(u,v) ↔ P=p ∧ C=c := by
      have ⟨b,l,t⟩ := eq P C pP pC
      constructor
      · intro m; rw [m] at l t; have same : P/(P+C)=x := anti.injOn (Ioo_subset_Icc_self b) hx (by
          rw [hit]; apply (eq_div_iff (pow_ne_zero _ pu.ne')).mpr; exact t.symm)
        rw [same] at l; have sum : P+C=s := (eq_div_iff (den _ hx).ne').mpr (by linarith only [l])
        rw [sum] at same
        have i := (div_eq_iff ps.ne').mp same
        exact ⟨i,by dsimp only [c]; linarith only [i,sum]⟩
      · rintro ⟨rfl,rfl⟩; have sum : p+c=s := by dsimp only [p,c]; ring
        rw [sum,show p/s=x by dsimp only [p]; exact mul_div_cancel_right₀ _ ps.ne'] at l t
        have one : (r p c).1=u := by rw [l]; dsimp only [s]; field_simp [(den x hx).ne']
        exact Prod.ext one (by rw [t,one,hit]; field_simp)
    exact ⟨(p,c),⟨pp,pc,(get _ _ pp pc).mpr ⟨rfl,rfl⟩⟩,fun ⟨P,C⟩ ⟨hp,hc,v⟩ =>
      Prod.ext ((get _ _ hp hc).mp v).1 ((get _ _ hp hc).mp v).2⟩
  · let q := fun x : ℝ => (4/3-16*x/9+2*x^2/3)/(2-x^2)^2
    refine ⟨q,by dsimp only [q]; fun_prop (disch := norm_num),by norm_num [q],?_⟩
    intro x hx; dsimp only [q,f]; field_simp [(den x hx).ne']; ring

end MathlibExt.Probability
