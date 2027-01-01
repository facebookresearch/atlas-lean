/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory

/-- **A delayed start can rule out a competing dead-time counter one setting earlier.**
At each intensity $\lambda=s+n$ with known $s\ge0$, observe an affine readout of the
long-run mean count rate for a homogeneous Poisson process. Both counters have fixed
positive dead times and positive readout gains. The first resets its dead interval of
length $\tau$ on every arrival: a count requires no arrival in the preceding interval,
giving rate $\lambda e^{-\lambda\tau}$. Up to offset and positive scale the sampled
response is $(s+n)q^n$ with $q=e^{-\tau}$. A counter that ignores arrivals during its
dead time instead saturates rationally, with a pole below zero intensity. Allowing an
arbitrary floor, it can match the first three levels exactly if and only if
$(1-q)s<2q-\sqrt{2q}$. Equality at the boundary is not enough. Even below the boundary,
no such rival matches all four.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.17, p. 178, asks for a sufficient statistic of Poisson counts.
Proved here: the three-versus-four discrimination boundary for the two counter curves.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem delayed_deadtime_counter_cutoff (s q : ℝ) (start : 0 ≤ s)
    (decay : q ∈ Set.Ioo (0 : ℝ) 1) :
    let P := fun n : ℕ => (s+n)*q^n
    let R := fun c g b : ℝ => fun n : ℕ => b-g/(c+s+n)
    let fit := fun m : ℕ => ∃ c>0,∃ g>0,∃ b : ℝ,∀ n≤m,P n=R c g b n
    (fit 2 ↔ (1-q)*s<2*q-Real.sqrt (2*q)) ∧ ¬fit 3 := by
  intro P R fit; obtain ⟨qp,qu⟩ := decay; let A:=q-(1-q)*s; let D:=q*(A-(1-q))
  have delta : P 1-P 0=A ∧ P 2-P 1=D ∧ P 3-P 2=q^2*(A-2*(1-q)) := by
    dsimp [P,A,D]; constructor; · ring
    exact ⟨by ring,by ring⟩
  have dif c g b (n : ℕ) (cp : 0<c) :
      R c g b (n+1)-R c g b n=g/((c+s+n)*(c+s+n+1)) := by
    dsimp only [R]; push_cast; field_simp [(by positivity : 0<c+s+n).ne',
      (by positivity : 0<c+s+n+1).ne']; ring
  let r:=Real.sqrt (2*q); have rp : 0<r := Real.sqrt_pos.mpr (by positivity)
  have sq : r^2=2*q := Real.sq_sqrt (by positivity)
  have comp : D*(s+2)-s*A=(A+q)^2-2*q := by dsimp [D,A]; ring
  have necessary c g b (cp : 0<c) (gp : 0<g) (reads : ∀ n≤2,P n=R c g b n) :
      0<A ∧ A*(c+s)=D*(c+s+2) := by
    have a:=dif c g b 0 cp; have d:=dif c g b 1 cp
    norm_num only [Nat.cast_zero,Nat.cast_one,add_zero,Nat.reduceAdd] at a d
    rw [←reads 0 (by decide),←reads 1 (by decide),delta.1] at a
    rw [←reads 1 (by decide),←reads 2 (by decide),delta.2.1] at d
    refine ⟨a ▸ div_pos gp (by positivity),?_⟩
    have l:=(eq_div_iff (by positivity : 0<(c+s)*(c+s+1)).ne').mp a
    have h:=(eq_div_iff (by positivity : 0<(c+s+1)*(c+s+1+1)).ne').mp d
    apply mul_right_cancel₀ (by positivity : 0<c+s+1).ne'; linear_combination l-h
  constructor
  · constructor
    · rintro ⟨c,cp,g,gp,b,h⟩; obtain ⟨ap,m⟩ := necessary c g b cp gp h
      have pos : 0<A-D := by
        dsimp only [D]; nlinarith only [mul_pos ap (sub_pos.mpr qu),mul_pos qp (sub_pos.mpr qu)]
      have z : 0<(A+q)^2-r^2 := by nlinarith only [comp,sq,m,mul_pos cp pos]
      have gt : r<A+q := by
        by_contra! low; nlinarith only [z,mul_self_le_mul_self (add_pos ap qp).le low]
      dsimp only [A] at gt; linarith
    · intro cond; change (1-q)*s<2*q-r at cond
      have rq : q<r := by
        by_contra! rev
        nlinarith only [sq,mul_self_le_mul_self rp.le rev,mul_pos qp (sub_pos.mpr qu),qp]
      have large : r<A+q := by dsimp [A]; linarith
      have ap : 0<A := by linarith
      have val : 0<D*(s+2)-s*A := by
        rw [comp,←sq]; nlinarith only [mul_pos (sub_pos.mpr large) (by linarith : 0<A+q+r)]
      have diff : 0<A-D := by
        dsimp only [D]; nlinarith only [mul_pos ap (sub_pos.mpr qu),mul_pos qp (sub_pos.mpr qu)]
      let c:=(D*(s+2)-s*A)/(A-D); have cp : 0<c := div_pos val diff
      have cal : c*(A-D)=D*(s+2)-s*A := div_mul_cancel₀ _ diff.ne'
      let g:=A*(s+c)*(s+c+1); have gp : 0<g := by dsimp only [g]; positivity
      let b:=P 0+g/(s+c); have first : P 0=R c g b 0 := by simp [R,b,add_comm]
      have h:=dif c g b 0 cp; have j:=dif c g b 1 cp
      norm_num only [Nat.cast_zero,Nat.cast_one,add_zero,Nat.reduceAdd] at h j
      have h1 : P 1=R c g b 1 := by
        have eq : g/((c+s)*(c+s+1))=A := by dsimp only [g]; field_simp; ring
        rw [eq,←first] at h; linarith only [h,delta.1]
      have h2 : P 2=R c g b 2 := by
        have eq : g/((c+s+1)*(c+s+1+1))=D := by
          apply (div_eq_iff (by positivity : 0<(c+s+1)*(c+s+1+1)).ne').mpr
          dsimp only [g]; linear_combination (s+c+1)*cal
        rw [eq,←h1] at j; linarith only [j,delta.2.1]
      exact ⟨c,cp,g,gp,b,fun n hn => by interval_cases n <;> assumption⟩
  · rintro ⟨c,cp,g,gp,b,reads⟩
    obtain ⟨ap,e⟩ := necessary c g b cp gp (fun n hn => reads n (by omega))
    have d0:=dif c g b 0 cp; have d1:=dif c g b 1 cp; have d2:=dif c g b 2 cp
    norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero,Nat.reduceAdd] at d0 d1 d2
    rw [←reads 0 (by decide),←reads 1 (by decide),delta.1] at d0
    rw [←reads 1 (by decide),←reads 2 (by decide),delta.2.1] at d1
    rw [←reads 2 (by decide),←reads 3 (by decide),delta.2.2] at d2
    have pos : 0<A*(q^2*(A-2*(1-q)))-D^2 := by
      rw [d2,d0,d1]; let z:=c+s; have zp : 0<z := by dsimp [z]; positivity
      have ds : z+1+1=z+2 := by ring
      change 0<g/(z*(z+1))*(g/((z+2)*(z+2+1)))-(g/((z+1)*(z+1+1)))^2
      rw [ds]; have id : g/(z*(z+1))*(g/((z+2)*(z+2+1)))-(g/((z+1)*(z+2)))^2=
          2*g^2/(z*(z+1)^2*(z+2)^2*(z+2+1)) := by field_simp; ring
      rw [id]; positivity
    dsimp only [D] at pos; nlinarith only [pos,sq_nonneg (q*(1-q))]

end InformationTheory
