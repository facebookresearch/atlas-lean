/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Future totals and innovation variance of a fixed-slot reservoir.**
After $n$ stream records, estimate their total by $n$ times the mean $A$ of the $K$ retained
values. When a value $x$ arrives, given the past and $x$, replace just slot $i$ with
probability $1/(n+1)$ for each $i$, these alternatives mutually exclusive; leave all $K$
slots unchanged with probability $1-K/(n+1)$, where $1\le K\le n$. The next total estimate
minus the old estimate and minus
$x$ has conditional mean zero. Its conditional variance is $(n+1)V/K$ plus
$((n+1)/K-1)(x-A)^2$, where $V$ is the within-reservoir mean squared deviation. After any
fixed finite continuation, the conditional expected terminal total is the old estimate
plus the sum of the arrivals. Thus the conditional forecast carries forward the current
error in the estimated total.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.51, p. 186 (sampling without replacement).
Proved here: the conditional total forecast and the exact one-step variance.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reservoir_snapshot_innovation (k : ℕ) :
    let K := k+1; let c : ℝ := K
    let A := fun y : Fin K → ℝ => (∑ i,y i)/c
    let step := fun (n : ℕ) (y : Fin K → ℝ) (x : ℝ) (g : (Fin K → ℝ) → ℝ) =>
      (1-c/(n+1:ℝ))*g y+(∑ i,g (Function.update y i x))/(n+1:ℝ)
    let forecast := fun xs : List ℝ => xs.foldr
      (fun x (rest : ℕ → (Fin K → ℝ) → ℝ) n y => step n y x (rest (n+1)))
      (fun n y => (n:ℝ)*A y)
    (∀ (xs : List ℝ) (n : ℕ) (y : Fin K → ℝ),K≤n → forecast xs n y=n*A y+xs.sum) ∧
      ∀ (n : ℕ) (y : Fin K → ℝ) (x : ℝ),K≤n →
      let e := fun z => (n+1:ℝ)*A z-n*A y-x
      step n y x e=0 ∧ step n y x (fun z => e z^2)=
        ((n+1:ℝ)/c)*((∑ i,(y i-A y)^2)/c)+((n+1:ℝ)/c-1)*(x-A y)^2 := by
  classical
  intro K c A step forecast
  have cp : 0<c := by dsimp [c,K]; positivity
  have sumY y : (∑ i,y i)=c*A y := by dsimp only [A]; field_simp [cp.ne']
  have upd (y : Fin K → ℝ) i x : A (Function.update y i x)=A y+(x-y i)/c := by
    dsimp only [A]; rw [←add_div]; congr 1
    have pt j : Function.update y i x j=y j+(if j=i then x-y i else 0) := by
      by_cases h : j=i <;> simp_all
    simp_rw [pt,sum_add_distrib]; simp
  have mean (n : ℕ) y x : step n y x A=A y+(x-A y)/(n+1:ℝ) := by
    dsimp only [step]; simp_rw [upd,sum_add_distrib,←sum_div,sum_sub_distrib]; rw [sumY y]; simp [c]
    field_simp [show (K:ℝ)≠0 from cp.ne']; ring
  have affine (n : ℕ) y x a b : step n y x (fun z => a*A z+b)=a*step n y x A+b := by
    dsimp only [step]; simp_rw [sum_add_distrib,←mul_sum]; simp [c]; field_simp; ring
  refine ⟨?_,?_⟩
  · intro xs; induction xs with
    | nil => intro n y _; simp [forecast]
    | cons x xs ih =>
      intro n y hn; change step n y x (forecast xs (n+1))=_
      have he : forecast xs (n+1)=fun z => ((n:ℝ)+1)*A z+xs.sum := by
        funext z; simpa using ih (n+1) z (by omega)
      rw [he,affine,mean,List.sum_cons]; field_simp; ring
  · intro n y x _ e; let u : ℝ := n+1; let M := A y
    have up : 0<u := by dsimp [u]; positivity
    have self : e y=M-x := by dsimp only [e,M]; ring
    have replace i : e (Function.update y i x)=(M-x)+u/c*(x-y i) := by
      dsimp only [e,M,u]; rw [upd]; ring
    have linear : (∑ i,(x-y i))=c*(x-M) := by rw [sum_sub_distrib,sumY y]; simp [c,M]; ring
    have center : (∑ i,(y i-M))=0 := by rw [sum_sub_distrib,sumY y]; simp [c,M]
    have quad : (∑ i,(x-y i)^2)=(∑ i,(y i-M)^2)+c*(x-M)^2 := by
      have pt i : (x-y i)^2=(y i-M)^2-2*(x-M)*(y i-M)+(x-M)^2 := by ring
      simp_rw [pt,sum_add_distrib,sum_sub_distrib,←mul_sum,center]; simp [c]
    constructor
    · have v : e=fun z => u*A z+(-n*A y-x) := by funext z; dsimp only [e,u]; ring
      rw [v,affine,mean]; dsimp only [u]; field_simp; ring
    · dsimp only [step]; simp_rw [self,replace,add_sq,mul_pow,mul_assoc,sum_add_distrib,←mul_sum]
      rw [linear,quad]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      change (1-c/u)*(M-x)^2+_/u=u/c*((∑ i,(y i-M)^2)/c)+(u/c-1)*(x-M)^2
      change (1-c/u)*(M-x)^2+(c*(M-x)^2+2*((M-x)*(u/c*(c*(x-M))))+
        (u/c)^2*((∑ i,(y i-M)^2)+c*(x-M)^2))/u=_
      field_simp [cp.ne',up.ne']; ring

end InformationTheory
