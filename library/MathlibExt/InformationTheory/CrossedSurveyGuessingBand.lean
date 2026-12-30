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

/-- **Crossed randomized-response readings give a sharp prevalence band with hidden guessers.**
At two flip rates $0<r<s<1/2$ ask the same binary question. Compliers independently flip
their true answer at the assigned rate. Other respondents either answer truthfully both times
or guess independent fair bits. The three response types may depend on the truth. Observe the
two yes fractions $x,y$ and the disagreement fraction $z$. Put $k=r+s-2rs$,
$e=(y-x)/(s-r)$ and $h=x-re$. The largest possible guessing mass is $G=2(z-k|e|)$ when
the data fit. A target prevalence lies in $[h-G/2,h+G/2]$ exactly when it fits, provided
$G\ge0$ and the two truthful masses at this extremal fit are nonnegative. Those masses are
$h-G/2-(|e|-e)/2$ and $1-h-G/2-(|e|+e)/2$. If one condition fails, no prevalence fits.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, studies conditionally independent binary readings.
Proved here: the complete prevalence interval under mixed truthful, guessing and flip behavior.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem crossed_survey_guessing_band (r s x y z t : ℝ) (rp : 0 < r) (rs : r < s)
    (sh : s < 1 / 2) :
    let k := r+s-2*r*s; let e := (y-x)/(s-r); let h := x-r*e; let G := 2*(z-k*|e|)
    let A := (|e|+e)/2; let B := (|e|-e)/2
    let U := 1-h-G/2-A; let V := h-G/2-B
    let mean := fun q a b d g : ℝ => q*a+(1-q)*b+d+g/2
    (∃ a b c d f j : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ 0≤f ∧ 0≤j ∧ a+b+c+d+f+j=1 ∧
      mean r a b d (f+j)=x ∧ mean s a b d (f+j)=y ∧ k*(a+b)+(f+j)/2=z ∧ b+d+j=t) ↔
        0≤G ∧ 0≤U ∧ 0≤V ∧ |t-h|≤G/2 := by
  intro k e h G A B U V mean
  have sr := sub_pos.mpr rs; have sp := rp.trans rs
  have kp : 0<k := by
    dsimp only [k]; nlinarith only [mul_pos rp (show 0<1-s by linarith only [sh]),
      mul_pos sp (show 0<1-r by linarith only [rs,sh])]
  have kh : 0<1/2-k := by
    dsimp only [k]; nlinarith only [mul_pos (show 0<1-2*r by linarith only [rs,sh])
      (show 0<1-2*s by linarith only [sh])]
  have id : e*(s-r)=y-x := div_mul_cancel₀ _ sr.ne'
  have marg : h+r*e=x := by dsimp only [h]; ring
  have marg' : h+s*e=y := by linarith only [id,marg]
  constructor
  · rintro ⟨a,b,c,d,f,j,an,bn,cn,dn,fn,jn,total,first,second,dis,target⟩
    dsimp only [mean] at first second
    have eq : e=a-b := by apply (mul_right_cancel₀ sr.ne'); linarith only [id,first,second]
    have m : h=b+d+(f+j)/2 := by rw [eq] at marg; linarith only [first,marg]
    have size : |e|≤a+b := by rw [eq,abs_le]; constructor <;> linarith only [an,bn]
    have gap : G-(f+j)=2*k*(a+b-|e|) := by dsimp only [G]; linarith only [dis]
    have bigger : f+j≤G := by nlinarith only [gap,mul_nonneg kp.le (sub_nonneg.mpr size)]
    have tu : U-c=(1/2-k)*(a+b-|e|) := by dsimp only [U,A]; linarith only [eq,m,total,gap]
    have tv : V-d=(1/2-k)*(a+b-|e|) := by dsimp only [V,B]; linarith only [eq,m,gap]
    have inc := mul_nonneg kh.le (sub_nonneg.mpr size)
    exact ⟨(add_nonneg fn jn).trans bigger,by linarith only [tu,inc,cn],
      by linarith only [tv,inc,dn],
      abs_le.mpr ⟨by linarith only [target,m,bigger,jn],by linarith only [target,m,bigger,fn]⟩⟩
  · rintro ⟨_,un,vn,band⟩
    let j := t-h+G/2; let f := h-t+G/2; have fs : f+j=G := by dsimp only [f,j]; ring
    have a : 0≤A := by dsimp only [A]; linarith only [neg_abs_le e]
    have b : 0≤B := by dsimp only [B]; linarith only [le_abs_self e]
    have ab : A-B=e := by dsimp only [A,B]; ring
    have sum : A+B=|e| := by dsimp only [A,B]; ring
    refine ⟨A,B,U,V,f,j,a,b,un,vn,by dsimp only [f]; linarith only [(abs_le.mp band).2],
      by dsimp only [j]; linarith only [(abs_le.mp band).1],?_,?_,?_,?_,?_⟩
    · dsimp only [U,V,f,j]; ring
    · dsimp only [mean,V]; rw [fs]; linear_combination marg+r*ab
    · dsimp only [mean,V]; rw [fs]; linear_combination marg'+s*ab
    · rw [sum,fs]; dsimp only [G]; ring
    · dsimp only [V,j]; ring

end InformationTheory
