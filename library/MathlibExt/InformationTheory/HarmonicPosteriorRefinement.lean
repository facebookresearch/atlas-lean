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

/-- **Value of side information for posterior reverse-chi-square loss.**
For each signal value $s$ and symbol $i$, let $a_{si}>0$ be the posterior expected reciprocal of
the unknown symbol probability. The normalized reciprocal row is the unique Bayes act at $s$.
The risk saved by observing the signal equals a weighted sum of squared changes from the optimal
constant act. It vanishes precisely when all normalized reciprocal rows coincide, even if their
unnormalized values differ.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.6(e), p. 662, poses the reverse-chi-square Bayes-act
formula (VI.9); Exercise VI.9, p. 664, treats estimation under that loss. The finite-table
act identity, its refinement gain and the equality criterion for positive signal masses
are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem harmonic_posterior_refinement {S I : Type*} [Fintype S] [Fintype I] [Nonempty I]
    (p : S → ℝ) (a : S → I → ℝ) (hp : ∀ s, 0 < p s) (ha : ∀ s i, 0 < a s i)
    (law : ∑ s, p s = 1) :
    let b := fun i => ∑ s,p s*a s i
    let Z := fun (v : I → ℝ) => ∑ i,(v i)⁻¹
    let act := fun v i => (v i)⁻¹/Z v
    let risk := fun (v x : I → ℝ) => (∑ i,v i*(x i)^2)-1
    let gain := risk b (act b)-(∑ s,p s*risk (a s) (act (a s)))
    (∀ s, (∑ i,act (a s) i)=1 ∧ ∀ x : I → ℝ,(∑ i,x i)=1 →
      risk (a s) x-risk (a s) (act (a s))=(∑ i,a s i*(x i-act (a s) i)^2)) ∧
      gain=(∑ s,p s*(∑ i,a s i*(act b i-act (a s) i)^2)) ∧
      0≤gain ∧ (gain=0 ↔ ∀ s, act (a s)=act b) := by
  classical
  intro b Z act risk gain
  have sn : (univ : Finset S).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at law; norm_num at law
  have bp i : 0<b i := sum_pos (fun s _ => mul_pos (hp s) (ha s i)) sn
  have zp v (hv : ∀ i,0<v i) : 0<Z v := sum_pos (fun i _ => inv_pos.mpr (hv i)) univ_nonempty
  have mass v (hv : ∀ i,0<v i) : (∑ i,act v i)=1 := by
    dsimp only [act]; rw [←sum_div]; exact div_self (zp v hv).ne'
  have gap v (hv : ∀ i,0<v i) x (hx : (∑ i,x i)=1) :
      risk v x-risk v (act v)=(∑ i,v i*(x i-act v i)^2) := by
    have coeff i : v i*act v i=(Z v)⁻¹ := by dsimp only [act]; field_simp [(hv i).ne',(zp v hv).ne']
    have pt i : v i*(x i-act v i)^2=v i*(x i)^2-v i*(act v i)^2-
        2*(Z v)⁻¹*(x i-act v i) := by linear_combination -2*(x i-act v i)*(coeff i)
    simp_rw [pt,sum_sub_distrib,←mul_sum]; rw [sum_sub_distrib,hx,mass v hv]
    dsimp only [risk]; ring
  have avg (x : I → ℝ) : risk b x=∑ s,p s*risk (a s) x := by
    dsimp only [risk,b]
    simp_rw [sum_mul,sum_comm (s:=univ) (t:=univ) (f:=fun i s => p s*a s i*(x i)^2),
      mul_assoc,←mul_sum,mul_sub,mul_one,sum_sub_distrib,law]
  have id : gain=∑ s,p s*(∑ i,a s i*(act b i-act (a s) i)^2) := by
    dsimp only [gain]; rw [avg,←sum_sub_distrib]; apply sum_congr rfl; intro s _
    rw [←mul_sub,gap _ (ha s) _ (mass _ bp)]
  have nn s i : 0≤a s i*(act b i-act (a s) i)^2 := mul_nonneg (ha s i).le (sq_nonneg _)
  have row s := sum_nonneg (s:=univ) fun i _ => nn s i
  have all s := mul_nonneg (hp s).le (row s)
  refine ⟨fun s => ⟨mass _ (ha s),gap _ (ha s)⟩,id,id ▸ sum_nonneg (fun s _ => all s),?_⟩
  rw [id]; constructor
  · intro h s; funext i
    have each := (sum_eq_zero_iff_of_nonneg (fun s _ => all s)).mp h s (mem_univ _)
    have z := (mul_eq_zero.mp each).resolve_left (hp s).ne'
    have z' := (sum_eq_zero_iff_of_nonneg (fun i _ => nn s i)).mp z i (mem_univ _)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z').resolve_left (ha s i).ne'))).symm
  · intro h; simp [h]

end InformationTheory
