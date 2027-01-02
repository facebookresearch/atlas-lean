/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace InformationTheory

/-- **Every fifth lag, and only a fifth lag, breaks the four-reading ambiguity of a single tone.**
A stationary random-phase sinusoid has lag correlation $T_n(x)=\cos(n\theta)$ where
$x=\cos\theta$ lies strictly between minus one and one. The meter adds an unknown real
baseline and multiplies the correlation by an unknown nonzero gain of either sign. Two
different frequency cosines can match at each of lags one through four exactly when both
solve $4x^2+2x=1$. Once their affine calibrations match at those lags, they continue to
match at *every* lag not divisible by five and fail at *every* multiple, including zero.
Thus arbitrarily many uncalibrated non-fifth readings can miss the rival.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 419, mentions sinusoidal waveforms in discussing signal representation.
Proved here: the exceptional cosine pair and its entire lag-separation pattern.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fifth_lag_tone_alias (x y : ℝ) (cx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (cy : y ∈ Set.Ioo (-1 : ℝ) 1) (ne : x ≠ y) :
    let C := fun z : ℝ => fun n : ℕ => ((fun v : ℝ × ℝ => (v.2,2*z*v.2-v.1))^[n] (1,z)).1
    let eq := fun a b A B : ℝ => fun n => b+a*C x n=B+A*C y n
    let fit := fun a b A B => a≠0 ∧ A≠0 ∧ ∀ n∈Finset.Icc 1 4,eq a b A B n
    ((∃ a b A B,fit a b A B) ↔ 4*x^2+2*x=1 ∧ 4*y^2+2*y=1) ∧
      ∀ a b A B,fit a b A B → ∀ n : ℕ,eq a b A B n ↔ ¬5∣n := by
  intro C eq fit
  let T := fun z : ℝ => fun v : ℝ × ℝ => (v.2,2*z*v.2-v.1)
  have low (z : ℝ) : C z 1=z ∧ C z 2=2*z^2-1 ∧ C z 3=4*z^3-3*z ∧ C z 4=8*z^4-8*z^2+1 := by
    dsimp [C,Function.iterate_succ_apply]; constructor; · ring
    exact ⟨by ring,by ring,by ring⟩
  have root a b A B (hit : fit a b A B) : 4*x^2+2*x=1 ∧ 4*y^2+2*y=1 := by
    obtain ⟨an,An,f⟩ := hit
    have e1:=f 1 (by decide); have e2:=f 2 (by decide)
    have e3:=f 3 (by decide); have e4:=f 4 (by decide)
    dsimp only [eq] at e1 e2 e3 e4
    obtain ⟨x1,x2,x3,x4⟩:=low x; obtain ⟨y1,y2,y3,y4⟩:=low y
    rw [x1,y1] at e1; rw [x2,y2] at e2; rw [x3,y3] at e3; rw [x4,y4] at e4
    have ex : a*(x-y)*(x-1)*(4*x^2+2*x-1)=0 := by
      linear_combination (e4-(1+2*y)*e3+(1+2*y)*e2-e1)/2
    have ey : A*(x-y)*(y-1)*(4*y^2+2*y-1)=0 := by
      linear_combination (e4-(1+2*x)*e3+(1+2*x)*e2-e1)/2
    exact ⟨by linarith only [(mul_eq_zero.mp ex).resolve_left (mul_ne_zero (mul_ne_zero an
      (sub_ne_zero.mpr ne)) (sub_ne_zero.mpr cx.2.ne))],
      by linarith only [(mul_eq_zero.mp ey).resolve_left (mul_ne_zero (mul_ne_zero An
      (sub_ne_zero.mpr ne)) (sub_ne_zero.mpr cy.2.ne))]⟩
  have sum (h : 4*x^2+2*x=1 ∧ 4*y^2+2*y=1) : x+y= -1/2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination (h.1-h.2)/4
  have cycle (u v : ℝ) (h : 4*u^2+2*u=1) (k : u+v= -1/2) :
      ∀ n,C u n=if n%5=0 then 1 else if n%5=1 ∨ n%5=4 then u else v := by
    have uv : 2*u*u-1=v := by nlinarith only [h,k]
    have vv : 2*u*v-u=v := by linear_combination (2*u-1)*k-h/2
    have vu : 2*u*v-v=u := by linarith only [vv]
    have back : 2*u*u-v=1 := by linarith only [uv]
    have five : (T u)^[5] (1,u)=(1,u) := by
      have s1 : T u (1,u)=(u,v) := Prod.ext rfl uv
      have s2 : T u (u,v)=(v,v) := Prod.ext rfl vv
      have s3 : T u (v,v)=(v,u) := Prod.ext rfl vu
      have s4 : T u (v,u)=(u,1) := Prod.ext rfl back
      have s5 : T u (u,1)=(1,u) := Prod.ext rfl (by dsimp [T]; ring)
      change T u (T u (T u (T u (T u (1,u)))))=(1,u); rw [s1,s2,s3,s4,s5]
    have period n : C u (n+5)=C u n := by
      change ((T u)^[n+5] (1,u)).1=((T u)^[n] (1,u)).1; rw [Function.iterate_add_apply,five]
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases lt : n<5
      · interval_cases n <;> norm_num [C,Function.iterate_succ_apply,uv,vv,vu,back]
      · have e : n=n-5+5 := by omega
        rw [e,period,ih (n-5) (by omega)]; simp
  constructor
  · constructor
    · rintro ⟨a,b,A,B,h⟩; exact root _ _ _ _ h
    · intro h; have k:=sum h; refine ⟨1,0,-1,x+y,by norm_num,by norm_num,?_⟩; intro n hn
      have lim := Finset.mem_Icc.mp hn; have nz : n%5≠0 := by omega
      dsimp only [eq]; rw [cycle x y h.1 k,cycle y x h.2 (by linarith only [k])]; simp [nz]
      split <;> ring
  · intro a b A B hit n; have h:=root _ _ _ _ hit; have k:=sum h
    have e1:=hit.2.2 1 (by decide); have e2:=hit.2.2 2 (by decide)
    dsimp only [eq] at e1 e2 ⊢
    simp only [cycle x y h.1 k,cycle y x h.2 (by linarith only [k])] at e1 e2 ⊢
    norm_num at e1 e2; by_cases mod : n%5=0
    · have dg : a= -A := by apply mul_right_cancel₀ (sub_ne_zero.mpr ne); linear_combination e1-e2
      have fail : b+a≠B+A := by
        intro e; rw [←neg_eq_iff_eq_neg.mpr dg] at e e1
        have z : a*(2-x-y)=0 := by linear_combination e-e1
        exact (mul_ne_zero hit.1 (by linarith only [cx.2,cy.2])) z
      simp [mod,Nat.dvd_of_mod_eq_zero mod,fail]
    · have nd : ¬5∣n := fun d => mod (Nat.mod_eq_zero_of_dvd d)
      simp only [mod,ite_false]; split <;> simp_all

end InformationTheory
