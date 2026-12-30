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

/-- **The peak location and height of a finite odds response calibrate a binary channel.**
For input odds $x$, let $F(x)$ be the reported odds after a positive binary channel
with success probabilities $a<b$. Fix a multiplier $t>1$, and compare $F(tx)$ with
$F(x)$ without retaining either absolute output. The ratio has just one maximizer
on the positive axis. Its height and position recover both channel probabilities.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite full-support laws. The
finite-span odds-response inverse is proved here. -/
theorem finite_odds_peak_calibration (a b t : ℝ) (pa : 0 < a) (ab : a < b) (bb : b < 1)
    (ht : 1 < t) :
    let F := fun x : ℝ => (a+b*x)/(1-a+(1-b)*x)
    let A := a/b; let B := (1-a)/(1-b); let T := sqrt t; let x := sqrt A*sqrt B/T
    let R := fun z => F (t*z)/F z; let H := R x; let v := sqrt H
    let r := (v*T-1)/(T-v); let L := x*T/r; let U := x*T*r
    0<x ∧ (∀ y>0,R y≤H ∧ (R y=H ↔ y=x)) ∧ 1<v ∧ v<T ∧
      (U-1)/(U-L)=b ∧ L*((U-1)/(U-L))=a := by
  intro F A B T x R H v r L U; have pb := pa.trans ab; have pt := zero_lt_one.trans ht
  have d := sub_pos.mpr bb; have e : 0<1-a := by linarith only [bb,ab]
  have pA : 0<A := div_pos pa pb; have pB : 0<B := div_pos e d
  have Al : A<1 := (div_lt_one pb).mpr ab
  have Bh : 1<B := (one_lt_div d).mpr (by linarith only [ab])
  let l := sqrt A
  let u := sqrt B; have pl : 0<l := sqrt_pos.mpr pA; have pu : 0<u := sqrt_pos.mpr pB
  have ll : l^2=A := sq_sqrt pA.le; have uu : u^2=B := sq_sqrt pB.le
  have pT : 0<T := sqrt_pos.mpr pt; have ts : T^2=t := sq_sqrt pt.le
  have big : 1<T := by nlinarith only [ts,ht,pT]
  have sep : l<u := by nlinarith only [ll,uu,Al,Bh,pl,pu]
  have px : 0<x := div_pos (mul_pos pl pu) pT; have xt : x*T=l*u := div_mul_cancel₀ _ pT.ne'
  let N := fun z : ℝ => (t*z+B)*(z+A); let K := (t-1)*(B-A)
  have pk : 0<K := mul_pos (sub_pos.mpr ht) (sub_pos.mpr (Al.trans Bh))
  have pn z (pz : 0<z) : 0<N z := mul_pos (by positivity) (by positivity)
  have f z (pz : 0<z) : F z=(b/(1-b))*(z+A)/(z+B) := by
    have den : 0<1-a+(1-b)*z := by positivity
    dsimp only [F,A,B]; field_simp [pb.ne',d.ne',den.ne']; ring
  have shape z (pz : 0<z) : R z=1+K*z/N z := by
    dsimp only [R]; rw [f _ (mul_pos pt pz),f _ pz]; dsimp only [N,K]; field_simp; ring
  have ax : t*x^2=A*B := by rw [←ts,←ll,←uu]; nlinarith only [congrArg (fun y : ℝ => y^2) xt]
  have peak y (py : 0<y) : R y≤H ∧ (R y=H ↔ y=x) := by
    change R y≤R x ∧ (R y=R x ↔ y=x); rw [shape y py,shape x px]
    simp only [add_le_add_iff_left,add_right_inj,div_le_div_iff₀ (pn y py) (pn x px),
        div_eq_div_iff (pn y py).ne' (pn x px).ne']
    have id : x*N y-y*N x=t*x*(y-x)^2 := by dsimp only [N]; linear_combination (x-y)*(-ax)
    have cert : K*x*N y-K*y*N x=K*(t*x)*(y-x)^2 := by linear_combination K*id
    refine ⟨by nlinarith only [cert,mul_nonneg (mul_pos pk (mul_pos pt px)).le (sq_nonneg
        (y-x))],?_⟩
    constructor
    · intro eq; have zero : K*(t*x)*(y-x)^2=0 := by linarith only [cert,eq]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (mul_pos pk
          (mul_pos pt px)).ne'))
    · rintro rfl; rfl
  let h := (T*u+l)/(T*l+u); have den : 0<T*l+u := by positivity
  have posh : 0<h := div_pos (by positivity) den
  have raw : H=h^2 := by
    change R x=h^2; rw [shape x px]; dsimp only [N,K,h]; rw [show x=l*u/T from rfl]
    rw [←ll,←uu,←ts]; field_simp [pT.ne',den.ne']; ring
  have V : v=h := by dsimp only [v]; rw [raw,sqrt_sq posh.le]
  have one : 1<h := by
    apply (one_lt_div den).mpr; nlinarith only [mul_pos (sub_pos.mpr big) (sub_pos.mpr sep)]
  have cap : h<T := by
    apply (div_lt_iff₀ den).mpr
    nlinarith only [mul_pos pl (sub_pos.mpr (show 1<T^2 by linarith only [ts,ht]))]
  have ratio : r=u/l := by
    dsimp only [r]; rw [V]; apply (div_eq_div_iff (sub_pos.mpr cap).ne' pl.ne').mpr
    have eq := div_mul_cancel₀ (T*u+l) den.ne'; change h*(T*l+u)=T*u+l at eq; linear_combination eq
  have L0 : L=A := by dsimp only [L]; rw [xt,ratio]; field_simp; nlinarith only [ll]
  have U0 : U=B := by dsimp only [U]; rw [xt,ratio]; field_simp; nlinarith only [uu]
  have recB : (B-1)/(B-A)=b := by
    apply (div_eq_iff (sub_pos.mpr (Al.trans Bh)).ne').mpr; dsimp only [A,B]; field_simp; ring
  rw [L0,U0,V,recB]; exact ⟨px,peak,one,cap,rfl,div_mul_cancel₀ _ pb.ne'⟩

end MathlibExt.Probability
