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

/-- **Age cost of jitter in independently erased renewal updates.**
The length $X$ of an attempt interval is a finitely supported nonnegative integer of positive
mean $m+f$, where $m$ is a natural number and $0\le f\le1$. Each attempt succeeds with fixed
probability $p$, where $0<p\le1$. Let the first two moments of
the gap between deliveries satisfy the independent-restart equations. Its mean age (the ratio of
the second moment to twice the first) is minimized at fixed attempt frequency exactly by
intervals supported on $m,m+1$. The minimum includes a geometric retry term and the integer
rounding term $f(1-f)/(2(m+f))$. The excess is given exactly for any interval law.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.6, p. 266 (runs in independent Bernoulli trials).
Proved here: the delivery-age decomposition and the sharp integer jitter penalty.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erased_update_age_jitter {I : Type*} [Fintype I] (w : I → ℝ) (x : I → ℕ)
    (m : ℕ) (f p : ℝ) (hw : ∀ i, 0 < w i) (law : ∑ i, w i = 1)
    (hf : f ∈ Set.Icc 0 1) (hp : p ∈ Set.Ioc 0 1) (mu : 0 < (m : ℝ) + f)
    (mean : (∑ i, w i * x i) = m + f) :
    let u := (m:ℝ)+f
    let v := ∑ i,w i*(x i:ℝ)^2
    let best := u/2+(1-p)*u/p+f*(1-f)/(2*u)
    (1-f)*(m:ℝ)^2+f*((m:ℝ)+1)^2=u^2+f*(1-f) ∧ 0≤f*(1-f) ∧
      ∀ A B : ℝ, A=u+(1-p)*A → B=v+(1-p)*(2*u*A+B) →
        B/(2*A)-best=(∑ i,w i*((x i:ℝ)-m)*((x i:ℝ)-m-1))/(2*u) ∧
        best≤B/(2*A) ∧ (B/(2*A)=best ↔ ∀ i,x i=m ∨ x i=m+1) := by
  intro u v best
  refine ⟨by dsimp only [u]; ring,mul_nonneg hf.1 (sub_nonneg.mpr hf.2),?_⟩
  intro A B e₁ e₂
  have ma : p*A=u := by linarith only [e₁]
  have av : A=u/p := (eq_div_iff hp.1.ne').mpr (by linarith only [ma])
  have bv : p*B=v+2*(1-p)*u*A := by linarith only [e₂]
  let d := fun i => w i*((x i:ℝ)-m)*((x i:ℝ)-m-1)
  have fact i : d i=w i*(x i:ℝ)^2-((2*m:ℝ)+1)*(w i*x i)+((m:ℝ)^2+m)*w i := by dsimp only [d]; ring
  have total : (∑ i,d i)=v-u^2-f*(1-f) := by
    simp_rw [fact,sum_add_distrib,sum_sub_distrib,←mul_sum,mean,law]; dsimp only [u,v]; ring
  have eq : B/(2*A)-best=(∑ i,d i)/(2*u) := by
    rw [total,av]; rw [av] at bv; dsimp only [best]; have up : u ≠ 0 := mu.ne'
    field_simp [up,hp.1.ne'] at bv ⊢
    linear_combination bv
  have nn i : 0≤d i := by
    dsimp only [d]; rw [mul_assoc]; apply mul_nonneg (hw i).le
    rcases le_or_gt (x i) m with low|high
    · have l : (x i:ℝ)≤m := by exact_mod_cast low
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (by linarith only [l])
    · have l : (m:ℝ)+1≤x i := by exact_mod_cast high
      exact mul_nonneg (by linarith only [l]) (by linarith only [l])
  have z : ∀ i,d i=0 ↔ x i=m ∨ x i=m+1 := by
    intro i; dsimp only [d]; rw [mul_assoc,mul_eq_zero,or_iff_right (hw i).ne',mul_eq_zero]
    constructor
    · rintro (h|h)
      · left; exact_mod_cast sub_eq_zero.mp h
      · right; exact_mod_cast (show (x i:ℝ)=(m:ℝ)+1 by linarith only [h])
    · rintro (h|h) <;> simp [h]
  have un : 0<2*u := by change 0<2*((m:ℝ)+f); positivity
  refine ⟨eq,sub_nonneg.mp (eq ▸ div_nonneg (sum_nonneg fun i _ => nn i) un.le),?_⟩
  rw [←sub_eq_zero,eq,div_eq_zero_iff,or_iff_left un.ne',
    sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]
  simp [z]

end InformationTheory
