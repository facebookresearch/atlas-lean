/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

private theorem recordedParameters (d e A B : ℝ) (de : d < e) (pA : 0 < A)
    (pB : 0 < B) :
    let r := exp (-d); let q := exp (-e)
    let K := fun (i : ℕ) => A*r^i+B*q^i; let L := fun (i : ℕ) => K i/(i+K i)
    let y := fun (i : ℕ) => i*L i/(1-L i)
    let D := y 1*y 3-(y 2)^2; let S := (y 1*y 4-y 2*y 3)/D; let P := (y 2*y 4-(y 3)^2)/D
    let hi := (S+sqrt (S^2-4*P))/2; let lo := (S-sqrt (S^2-4*P))/2
    (hi,lo,(y 2-lo*y 1)/(hi*(hi-lo)),(hi*y 1-y 2)/(lo*(hi-lo)))=(r,q,A,B) := by
  intro r q K L y D S P hi lo
  have pr : 0<r := exp_pos _; have pq : 0<q := exp_pos _
  have lt : q<r := exp_lt_exp.mpr (neg_lt_neg de)
  have read (i : ℕ) (idxPos : 0 < i) : y i=K i := by
    have pos : 0<K i := add_pos (mul_pos pA (pow_pos pr i)) (mul_pos pB (pow_pos pq i))
    have idx : 0<(i:ℝ) := by exact_mod_cast idxPos
    dsimp only [y,L]; have den := add_pos idx pos
    rw [show 1-K i/(i+K i)=(i:ℝ)/(i+K i) by field_simp; ring]; field_simp [den.ne',idx.ne']
  have y1 := read 1 (by decide); have y2 := read 2 (by decide); have y3 := read 3 (by decide)
  have y4 := read 4 (by decide)
  have det : D=A*B*r*q*(r-q)^2 := by dsimp only [D]; rw [y1,y2,y3]; dsimp only [K]; ring
  have pos : 0<D := det ▸
    mul_pos (mul_pos (mul_pos (mul_pos pA pB) pr) pq) (sq_pos_of_pos (sub_pos.mpr lt))
  have sum : S=r+q := by apply (div_eq_iff pos.ne').mpr; rw [y1,y2,y3,y4,det]; dsimp only [K]; ring
  have prod : P=r*q := by apply (div_eq_iff pos.ne').mpr; rw [y2,y3,y4,det]; dsimp only [K]; ring
  have sq : S^2-4*P=(r-q)^2 := by rw [sum,prod]; ring
  have H : hi=r := by dsimp only [hi]; rw [sq,sqrt_sq (sub_nonneg.mpr lt.le),sum]; ring
  have h : lo=q := by dsimp only [lo]; rw [sq,sqrt_sq (sub_nonneg.mpr lt.le),sum]; ring
  rw [H,h]; simp only [Prod.mk.injEq]; refine ⟨trivial,trivial,?_,?_⟩
  · apply (div_eq_iff (mul_pos pr (sub_pos.mpr lt)).ne').mpr; rw [y1,y2]; dsimp only [K]; ring
  · apply (div_eq_iff (mul_pos pq (sub_pos.mpr lt)).ne').mpr; rw [y1,y2]; dsimp only [K]; ring

/-- **Four recorded-gap discounts give a sharp alias window for two different input rates.**
At every Poisson input, recorded or not, replace the previous deadline with a new
one. Draw the dead time independently of all waits and prior draws, choosing one of
two strictly positive durations with interior probabilities. Record the next input
if and only if the gap since this input clears the latest dead time. Use the resulting
recorded-gap Laplace transform $L$ below. Two different input intensities $x<y$ can
have identical gap discounts at $1,2,3,4$ only at the same ordered duration pair.
The durations must straddle $\log(y/x)/(y-x)$ strictly, and then exactly one pair of
mixing probabilities works. The resulting alias persists at every positive integer
discount, not merely at the four used for identification.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces products of finite laws. The random
two-duration recorder inverse and its source-rate ambiguity are proved here. -/
theorem two_dead_time_rate_aliases (x y d e D E : ℝ) (px : 0 < x) (xy : x < y)
    (de : d ∈ Ioo (0 : ℝ) e) (DE : D ∈ Ioo (0 : ℝ) E) :
    let L := fun (l p d e : ℝ) (i : ℕ) =>
      let K := l*p*exp (-l*d)*exp (-d)^i+l*(1-p)*exp (-l*e)*exp (-e)^i
      K/(i+K)
    let eq4 := fun p q => ∀ i : Fin 4,L x p d e (i.val+1)=L y q D E (i.val+1)
    let T := y/x; let a := exp ((y-x)*d); let b := exp ((y-x)*e)
    let p0 := (b-T)/(b-a); let q0 := p0*a/T; let pivot := log T/(y-x)
    ((∃ p∈Ioo (0:ℝ) 1,∃ q∈Ioo (0:ℝ) 1,eq4 p q) ↔ d=D ∧ e=E ∧ pivot∈Ioo d e) ∧
      ∀ p∈Ioo (0:ℝ) 1,∀ q∈Ioo (0:ℝ) 1,eq4 p q ↔
        d=D ∧ e=E ∧ p=p0 ∧ q=q0 ∧ ∀ i,L x p d e i=L y q D E i := by
  intro L eq4 T a b p0 q0 pivot
  have py := px.trans xy; have gap := sub_pos.mpr xy; have pos := div_pos py px
  have pa : 0<a := exp_pos _; have pb : 0<b := exp_pos _
  have ab : a<b := exp_lt_exp.mpr (mul_lt_mul_of_pos_left de.2 gap)
  have tx : T*x=y := div_mul_cancel₀ _ px.ne'
  have ratio z : exp (-x*z)=exp ((y-x)*z)*exp (-y*z) := by rw [←exp_add]; congr 1; ring
  have window : pivot∈Ioo d e ↔ a<T ∧ T<b := by
    change (d<log T/(y-x) ∧ log T/(y-x)<e) ↔ _
    rw [lt_div_iff₀ gap,div_lt_iff₀ gap,mul_comm d,mul_comm e,←exp_lt_exp,exp_log pos]
    exact and_congr_right fun _ => (log_lt_iff_lt_exp pos)
  let decode := fun (s : Fin 4 → ℝ) => let u := fun j : Fin 4 => ((j.val+1:ℕ):ℝ)*s j/(1-s j)
    let det := u 0*u 2-(u 1)^2; let S := (u 0*u 3-u 1*u 2)/det; let P := (u 1*u 3-(u 2)^2)/det
    let hi := (S+sqrt (S^2-4*P))/2; let lo := (S-sqrt (S^2-4*P))/2
    (hi,lo,(u 1-lo*u 0)/(hi*(hi-lo)),(hi*u 0-u 1)/(lo*(hi-lo)))
  have dec l p d e (pl : 0<l) (pp : p∈Ioo (0:ℝ) 1) (de : d<e) :
      decode (fun j => L l p d e (j.val+1))=
        (exp (-d),exp (-e),l*p*exp (-l*d),l*(1-p)*exp (-l*e)) := by
    exact recordedParameters d e (l*p*exp (-l*d)) (l*(1-p)*exp (-l*e)) de
      (mul_pos (mul_pos pl pp.1) (exp_pos _))
      (mul_pos (mul_pos pl (sub_pos.mpr pp.2)) (exp_pos _))
  have solve p q (pp : p∈Ioo (0:ℝ) 1) (pq : q∈Ioo (0:ℝ) 1) (h : eq4 p q) :
      d=D ∧ e=E ∧ p=p0 ∧ q=q0 ∧ a<T ∧ T<b := by
    have same := congrArg decode (funext h)
    rw [dec _ _ _ _ px pp de.2,dec _ _ _ _ py pq DE.2] at same
    simp only [Prod.mk.injEq] at same; obtain ⟨dx,ex,g,k⟩ := same
    have one := neg_inj.mp (exp_injective dx); have two := neg_inj.mp (exp_injective ex)
    rw [←one,ratio] at g; rw [←two,ratio] at k
    have eq1 : p*a=T*q := by
      apply mul_left_cancel₀ px.ne'; apply mul_right_cancel₀ (exp_pos (-y*d)).ne'
      change x*(p*exp ((y-x)*d))*_=x*(T*q)*_; linear_combination g-q*exp (-y*d)*tx
    have eq2 : (1-p)*b=T*(1-q) := by
      apply mul_left_cancel₀ px.ne'; apply mul_right_cancel₀ (exp_pos (-y*e)).ne'
      change x*((1-p)*exp ((y-x)*e))*_=x*(T*(1-q))*_; linear_combination k-(1-q)*exp (-y*e)*tx
    have t : T=p*a+(1-p)*b := by linarith only [eq1,eq2]
    have prec : p=p0 := by apply (eq_div_iff (sub_ne_zero.mpr ab.ne')).mpr; linear_combination t
    refine ⟨one,two,prec,?_,?_,?_⟩
    · apply (eq_div_iff pos.ne').mpr; rw [←prec]; linarith only [eq1]
    · nlinarith only [t,mul_pos (sub_pos.mpr pp.2) (sub_pos.mpr ab)]
    · nlinarith only [t,mul_pos pp.1 (sub_pos.mpr ab)]
  have all (one : d=D) (two : e=E) : ∀ i,L x p0 d e i=L y q0 D E i := by
    intro i; dsimp only [L]; rw [←one,←two]
    have id := div_mul_cancel₀ (b-T) (sub_ne_zero.mpr ab.ne')
    change p0*(b-a)=b-T at id
    have id2 : q0*T=p0*a := div_mul_cancel₀ _ pos.ne'
    have X : x*p0*exp (-x*d)=y*q0*exp (-y*d) := by
      rw [ratio]; change x*p0*(a*_)=_; linear_combination exp (-y*d)*(q0*tx-x*id2)
    have Y : x*(1-p0)*exp (-x*e)=y*(1-q0)*exp (-y*e) := by
      rw [ratio]; change x*(1-p0)*(b*_)=_
      linear_combination exp (-y*e)*(x*(id2-id)+(1-q0)*tx)
    rw [X,Y]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨p,h,q,k,f⟩; obtain ⟨dd,ee,_,_,w⟩ := solve _ _ h k f; exact ⟨dd,ee,window.mpr w⟩
  · rintro ⟨dd,ee,h⟩; obtain ⟨lo,hi⟩ := window.mp h
    have P : p0∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hi) (sub_pos.mpr ab),
      (div_lt_one (sub_pos.mpr ab)).mpr (by linarith only [lo])⟩
    refine ⟨p0,P,q0,⟨div_pos (mul_pos P.1 pa) pos,(div_lt_one pos).mpr ?_⟩,fun _ => all dd ee _⟩
    exact (show p0*a<a by simpa using mul_lt_mul_of_pos_right P.2 pa).trans lo
  · intro p pp q pq; exact ⟨fun h => by
      obtain ⟨dd,ee,rfl,rfl,_⟩ := solve _ _ pp pq h; exact ⟨dd,ee,rfl,rfl,all dd ee⟩,
      fun r i => r.2.2.2.2 _⟩

end MathlibExt.Probability
