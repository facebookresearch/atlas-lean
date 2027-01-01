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

/-- **Least-noise unbiased decoding of a hidden binary label.** The readout has distinct
class-conditional laws $P\ne Q$ on a finite alphabet and the class-one prior is $t$. A real report
must have conditional means zero and one, respectively. Write $M=(1-t)P+tQ$ and
$I=\sum_i(Q_i-P_i)^2/M_i$, and assume $M_i>0$ for every $i$. The unique minimum-squared-error report
is $t+(Q_i-P_i)/(M_i I)$. Its risk is $1/I-t(1-t)$, and the excess of any other unbiased report is
its squared distance to this report under $M$. The report need not lie in $[0,1]$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.11, p. 331 (observations from two class-conditional laws).
Proved here: the constrained optimal readout, risk and uniqueness.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem least_noise_unbiased_readout {I : Type*} [Fintype I] (p q : I → ℝ) (t : ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (different : p ≠ q) :
    let m := fun i => (1-t)*p i+t*q i
    let z := fun i => (q i-p i)/m i
    let J := ∑ i,m i*(z i)^2
    let g := fun i => t+z i/J
    let ok := fun f : I → ℝ => (∑ i,p i*f i)=0 ∧ (∑ i,q i*f i)=1
    let risk := fun f : I → ℝ => ∑ i, ((1-t)*p i*(f i)^2+t*q i*(f i-1)^2)
    (∀ i,0<m i) → 0<J ∧ ok g ∧ risk g=1/J-t*(1-t) ∧
      ∀ f,ok f → risk f-risk g=(∑ i,m i*(f i-g i)^2) ∧ (risk f=risk g ↔ f=g) := by
  intro m z J g ok risk pos
  have rel i : m i*z i=q i-p i := by dsimp only [z]; field_simp [(pos i).ne']
  have nn i := mul_nonneg (pos i).le (sq_nonneg (z i))
  have jp : 0<J := lt_of_le_of_ne (sum_nonneg fun i _ => nn i) fun eq => by
    apply different; funext i
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp eq.symm i (mem_univ _)
    have zero := sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (pos i).ne')
    have e := rel i; rw [zero,mul_zero] at e; linarith only [e]
  let U := ∑ i,p i*z i; let V := ∑ i,q i*z i
  have delta : J=V-U := by
    dsimp only [J,V,U]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _
    linear_combination z i*(rel i)
  have weight i : m i*z i=(1-t)*(p i*z i)+t*(q i*z i) := by dsimp only [m]; ring
  have zero : (1-t)*U+t*V=0 := by
    dsimp only [U,V]; rw [mul_sum,mul_sum,←sum_add_distrib]
    simp_rw [←weight,rel,sum_sub_distrib,hq,hp,sub_self]
  have u : U= -t*J := by linear_combination zero+t*delta
  have v : V=(1-t)*J := by linear_combination zero-(1-t)*delta
  have acts (a : I → ℝ) (m₁ : ∑ i,a i=1) : (∑ i,a i*g i)=t+(∑ i,a i*z i)/J := by
    dsimp only [g]; simp_rw [mul_add,mul_div_assoc',sum_add_distrib,←sum_div,←sum_mul,m₁,one_mul]
  have good : ok g := by
    constructor
    · rw [acts p hp]; change t+U/J=0; rw [u]; field_simp [jp.ne']; ring
    · rw [acts q hq]; change t+V/J=1; rw [v]; field_simp [jp.ne']; ring
  have form f (h : ok f) : risk f=(∑ i,m i*(f i)^2)-t := by
    have e i : (1-t)*p i*(f i)^2+t*q i*(f i-1)^2=m i*(f i)^2-2*t*(q i*f i)+t*q i := by
      dsimp only [m]; ring
    dsimp only [risk]; simp_rw [e,sum_add_distrib,sum_sub_distrib,←mul_sum,h.2,hq]; ring
  have dot f (h : ok f) : (∑ i,m i*f i*g i)=t^2+1/J := by
    have e i : m i*f i*g i=t*(1-t)*(p i*f i)+t^2*(q i*f i)+(q i*f i-p i*f i)/J := by
      dsimp only [g]; field_simp [jp.ne']; have e := rel i; dsimp only [m] at e ⊢
      linear_combination f i*e
    simp_rw [e,sum_add_distrib,←sum_div,sum_sub_distrib,←mul_sum,h.1,h.2]; ring
  have opt := dot g good; simp_rw [mul_assoc,←sq] at opt
  have value : risk g=1/J-t*(1-t) := by rw [form g good,opt]; ring
  refine ⟨jp,good,value,?_⟩; intro f h
  have e i : m i*(f i-g i)^2=m i*(f i)^2-2*(m i*f i*g i)+m i*(g i)^2 := by ring
  have gap : risk f-risk g=∑ i,m i*(f i-g i)^2 := by
    rw [form f h,value]; simp_rw [e,sum_add_distrib,sum_sub_distrib,←mul_sum,dot f h,opt]; ring
  refine ⟨gap,⟨?_,fun eq => eq ▸ rfl⟩⟩; intro eq; rw [eq,sub_self] at gap; funext i
  have nn j := mul_nonneg (pos j).le (sq_nonneg (f j-g j))
  have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp gap.symm i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pos i).ne'))

end InformationTheory
