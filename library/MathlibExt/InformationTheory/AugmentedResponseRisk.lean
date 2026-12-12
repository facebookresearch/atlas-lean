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

/-- **Exact bias and variance of an augmented two-arm response contrast.** A binary assignment
selects arm one with probability $0<p<1$. The conditional masses $a,b$ are two normalized
nonnegative vectors on a common finite index type (signed weights give only the algebraic
identities). The estimator uses a fixed working
probability $0<h<1$ and working means $v,u$ for arms one and zero. Its bias for the mean contrast is
$(p-h)K$, where $K=(m_1-v)/h+(m_0-u)/(1-h)$. Its variance is the sum of the within-arm noise terms
and $p(1-p)K^2$. Consequently unbiasedness under a wrong working probability is equivalent to
minimum variance over all working means. The two mean errors may cancel: neither mean needs to be
correct individually.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.28, p. 337 (importance sampling).
Proved here: the augmented contrast identities and the cancellation criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem augmented_response_risk {I : Type*} [Fintype I] (a b x y : I → ℝ)
    (aLaw : ∑ i, a i = 1) (bLaw : ∑ i, b i = 1) (p h : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hh : h ∈ Set.Ioo 0 1) :
    let EX := fun f : I → ℝ => ∑ i,a i*f i
    let EY := fun f : I → ℝ => ∑ i,b i*f i
    let m := EX x; let n := EY y
    let V := fun u v => v-u
    let E := fun u v (F : ℝ → ℝ) =>
      (1-p)*EX (fun i => F (V u v-(x i-u)/(1-h))) + p*EY (fun i => F (V u v+(y i-v)/h))
    let K := fun u v => (n-v)/h+(m-u)/(1-h)
    let N := (1-p)*EX (fun i => (x i-m)^2)/(1-h)^2 + p*EY (fun i => (y i-n)^2)/h^2
    ∀ u v : ℝ, E u v id-(n-m)=(p-h)*K u v ∧
      E u v (fun z => (z-E u v id)^2)=N+p*(1-p)*(K u v)^2 ∧
      (p≠h → (E u v id=n-m ↔ E u v (fun z => (z-E u v id)^2)=N)) := by
  intro EX EY m n V E K N u v
  have hn := hh.1.ne'; have cn := (sub_pos.mpr hh.2).ne'
  have linear (w z : I → ℝ) (mass : ∑ i,w i=1) (r s : ℝ) :
      (∑ i,w i*(r+s*z i))=r+s*(∑ i,w i*z i) := by
    simp_rw [mul_add,mul_left_comm _ s,sum_add_distrib,←sum_mul,←mul_sum,mass,one_mul]
  have quad (w z : I → ℝ) (mass : ∑ i,w i=1) (r s : ℝ) :
      (∑ i,w i*(r+s*(z i-(∑ j,w j*z j)))^2) =
      r^2+s^2*(∑ i,w i*(z i-(∑ j,w j*z j))^2) := by
    let q := ∑ j,w j*z j
    have center : (∑ i,w i*(z i-q))=0 := by
      simp_rw [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul]; exact sub_self _
    have pt i : w i*(r+s*(z i-q))^2=r^2*w i+(2*r*s)*(w i*(z i-q))+s^2*(w i*(z i-q)^2) := by ring
    change (∑ i,w i*(r+s*(z i-q))^2)=_; simp_rw [pt,sum_add_distrib,←mul_sum,mass,center]; ring
  let l := V u v-(m-u)/(1-h); let r := V u v+(n-v)/h
  have avg : E u v id=(1-p)*l+p*r := by
    dsimp only [E,EX,EY,id_eq,l,r,m,n];
    simp_rw [show ∀ z : ℝ,V u v-(z-u)/(1-h)=(V u v+u/(1-h))+(-(1/(1-h)))*z by intro; ring,
      show ∀ z : ℝ,V u v+(z-v)/h=(V u v-v/h)+(1/h)*z by intro; ring]
    rw [linear a x aLaw,linear b y bLaw]
  have bias : E u v id-(n-m)=(p-h)*K u v := by
    rw [avg]; dsimp only [l,r,V,K]; field_simp [hn,cn]; ring
  have left i : V u v-(x i-u)/(1-h)-E u v id= -p*K u v+(-(1/(1-h)))*(x i-m) := by
    rw [avg]; dsimp only [l,r,K]; ring
  have right i : V u v+(y i-v)/h-E u v id=(1-p)*K u v+(1/h)*(y i-n) := by
    rw [avg]; dsimp only [l,r,K]; ring
  have var : E u v (fun z => (z-E u v id)^2)=N+p*(1-p)*(K u v)^2 := by
    change (1-p)*(∑ i,a i*(V u v-(x i-u)/(1-h)-E u v id)^2)+
      p*(∑ i,b i*(V u v+(y i-v)/h-E u v id)^2)=_
    simp_rw [left,right]; rw [quad a x aLaw,quad b y bLaw]
    dsimp only [N,EX,EY,m,n]; field_simp [hn,cn]; ring
  refine ⟨bias,var,?_⟩; intro ne
  have non := mul_pos hp.1 (sub_pos.mpr hp.2)
  constructor
  · intro eq; rw [eq,sub_self] at bias
    have z := (mul_eq_zero.mp bias.symm).resolve_left (sub_ne_zero.mpr ne)
    rw [var,z]; ring
  · intro eq; rw [var,add_eq_left,mul_eq_zero,or_iff_right non.ne',sq_eq_zero_iff] at eq
    rw [eq,mul_zero,sub_eq_zero] at bias; exact bias

end InformationTheory
