/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **Optimal allocation of exposure time for weighted Poisson discoveries.**
A source of rate $r_i>0$ earns weight $w_i>0$ if at least one arrival is observed in its
assigned time. Given a positive cutoff $c$, the allocation $u_i=\max(0,\log(w_i r_i/c))/r_i$
uniquely maximizes expected discovery weight at its total time budget. The exact shortfall
of any competing allocation has two nonnegative terms: exponential curvature at all
sources and a linear cost for spending on sources whose initial marginal return is below
the cutoff. The zero-budget and inactive-source boundary cases are included.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson count likelihood).
Proved here: the exposure allocation, exact loss and uniqueness.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exposure_discovery_allocation {I : Type*} [Fintype I] (w r : I → ℝ) (c : ℝ)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 < r i) (hc : 0 < c) :
    let u := fun i => max 0 (log (w i*r i/c))/r i
    let Y := fun x : I → ℝ => ∑ i,w i*(1-exp (-r i*x i))
    let B := ∑ i,u i
    let ok := fun x : I → ℝ => (∀ i,0≤x i) ∧ (∑ i,x i)=B
    IsGreatest {z | ∃ x,ok x ∧ Y x=z} (Y u) ∧ ∀ x,ok x →
      Y u-Y x=(∑ i,w i*exp (-r i*u i)*(exp (-r i*(x i-u i))-1+r i*(x i-u i)))+
        (∑ i,x i*max 0 (c-w i*r i)) ∧ (Y x=Y u ↔ x=u) := by
  intro u Y B ok
  let a := fun i => w i*exp (-r i*u i)
  let b := fun i => max 0 (c-w i*r i)
  have ap i : 0<a i := mul_pos (hw i) (exp_pos _)
  have good : ok u := ⟨fun i => div_nonneg (le_max_left _ _) (hr i).le,rfl⟩
  have price i : a i*r i=c-b i ∧ u i*b i=0 := by
    by_cases low : w i*r i≤c
    · have z : u i=0 := by dsimp only [u]; rw [max_eq_left (log_nonpos
        (div_pos (mul_pos (hw i) (hr i)) hc).le ((div_le_one hc).mpr low)),zero_div]
      simp [a,b,z,max_eq_right (sub_nonneg.mpr low)]
    · have e : r i*u i=log (w i*r i/c) := by
        dsimp only [u]; rw [max_eq_right (log_nonneg ((one_le_div hc).mpr (le_of_not_ge low)))]
        field_simp [(hr i).ne']
      dsimp only [a,b]; rw [neg_mul, e,exp_neg,exp_log (div_pos (mul_pos (hw i) (hr i)) hc),
        max_eq_left (sub_nonpos.mpr (le_of_not_ge low)),sub_zero,mul_zero]; constructor
      · field_simp [(hw i).ne',(hr i).ne',hc.ne']
      · rfl
  have cert x (h : ok x) :
      (let K := fun i => a i*(exp (-r i*(x i-u i))-1+r i*(x i-u i))
       Y u-Y x=(∑ i,K i)+(∑ i,x i*b i) ∧ Y x≤Y u ∧ (Y x=Y u ↔ x=u)) := by
    intro K
    have delta i : w i*(1-exp (-r i*u i))-w i*(1-exp (-r i*x i))=
        K i+x i*b i+c*(u i-x i) := by
      have shift : exp (-r i*x i)=exp (-r i*u i)*exp (-r i*(x i-u i)) := by
        rw [←exp_add]; congr 1; ring
      rw [shift]; dsimp only [K]; change _=a i*(_-1+_)+_+_
      have prod := (price i).2; have e := (price i).1
      dsimp only [a] at *; linear_combination (u i-x i)*e-prod
    have id := sum_congr (rfl : (univ:Finset I)=univ) (fun i _ => delta i)
    simp_rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at id
    have bal : (∑ i,u i)-(∑ i,x i)=0 := sub_eq_zero.mpr h.2.symm
    have eq : Y u-Y x=(∑ i,K i)+(∑ i,x i*b i) := by
      rw [sum_sub_distrib,bal,mul_zero,add_zero] at id; exact id
    have tangent i : 0≤K i := mul_nonneg (ap i).le
      (by linarith only [add_one_le_exp (-r i*(x i-u i))])
    have nn := sum_nonneg (s:=univ) fun i _ => tangent i
    have pn := sum_nonneg (s:=univ) fun i _ => mul_nonneg (h.1 i) (le_max_left 0 (c-w i*r i))
    refine ⟨eq,by linarith only [eq,nn,pn],⟨?_,fun e => e ▸ rfl⟩⟩
    intro e; have z : (∑ i,K i)=0 := by linarith only [eq,e,nn,pn]
    funext i; by_contra neq; have strict := add_one_lt_exp
      (mul_ne_zero (neg_ne_zero.mpr (hr i).ne') (sub_ne_zero.mpr neq))
    have kp : 0<K i := mul_pos (ap i) (by linarith only [strict])
    exact kp.ne' ((sum_eq_zero_iff_of_nonneg (fun i _ => tangent i)).mp z i (mem_univ _))
  refine ⟨⟨⟨u,good,rfl⟩,?_⟩,fun x h => ⟨(cert x h).1,(cert x h).2.2⟩⟩
  rintro _ ⟨x,h,rfl⟩; exact (cert x h).2.1

end InformationTheory
