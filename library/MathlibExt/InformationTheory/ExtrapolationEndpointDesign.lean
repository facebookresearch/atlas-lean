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

/-- **Sharp variance bound and equality conditions for line extrapolation designs.**
Measure a line at sites in $[-1,1]$, assigning a positive fraction $p_i$ of observations
to site $x_i$; the $p_i$ are real weights, an approximate design. For centred pairwise uncorrelated
observation errors of variance one, let $c_i$ be the linear estimator's coefficient
per observation, in units of the reciprocal sample size. Unbiased prediction at $z>1$
requires $\sum p_ic_i=1$ and $\sum p_ic_ix_i=z$. The smallest sample-size-scaled variance
is $z^2$. Equality requires endpoint sites and $c_i=zx_i$ everywhere. The total mass at
$+1$ is then $(1+1/z)/2$; the endpoint design with this mass attains the bound.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (regression with known design).
Proved here: the extrapolation design, variance gap and rigidity of equality.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem extrapolation_endpoint_design {I : Type*} [Fintype I] (p x c : I → ℝ) (z : ℝ)
    (hz : 1 < z) (hp : ∀ i, 0 < p i) (bound : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (mass : ∑ i, p i = 1) (intercept : ∑ i, p i * c i = 1)
    (slope : ∑ i, p i * c i * x i = z) :
    let V := ∑ i,p i*(c i)^2
    let a := (1+1/z)/2
    V-z^2=(∑ i,p i*(c i-z*x i)^2)+z^2*(∑ i,p i*(1-(x i)^2)) ∧ z^2≤V ∧
      (V=z^2 ↔ ∀ i,(x i= -1 ∨ x i=1) ∧ c i=z*x i) ∧
      (V=z^2 → (∑ i,if x i=1 then p i else 0)=a) ∧
      0<a ∧ a<1 ∧ a*z+(1-a)*(-z)=1 ∧ a*z*1+(1-a)*(-z)*(-1)=z ∧ a*z^2+(1-a)*(-z)^2=z^2 := by
  classical
  intro V a
  have zp := zero_lt_one.trans hz
  have pt i : p i*(c i-z*x i)^2+z^2*(p i*(1-(x i)^2))=
      p i*(c i)^2-(2*z)*(p i*c i*x i)+z^2*p i := by ring
  have eq : V-z^2=(∑ i,p i*(c i-z*x i)^2)+z^2*(∑ i,p i*(1-(x i)^2)) := by
    rw [mul_sum,←sum_add_distrib]; simp_rw [pt,sum_add_distrib,sum_sub_distrib,←mul_sum,mass,slope]
    dsimp only [V]; ring
  have sq i : 0≤1-(x i)^2 := by
    have lower : 0 ≤ 1 + x i := by linarith only [(bound i).1]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (bound i).2) lower]
  have n₁ i := mul_nonneg (hp i).le (sq_nonneg (c i-z*x i))
  have n₂ i := mul_nonneg (hp i).le (sq i)
  have f := sum_nonneg (s:=univ) fun i _ => n₁ i; have g := sum_nonneg (s:=univ) fun i _ => n₂ i
  have sgn := mul_nonneg (sq_nonneg z) g
  have ties : V=z^2 ↔ ∀ i,(x i= -1 ∨ x i=1) ∧ c i=z*x i := by
    constructor
    · intro e i; rw [e,sub_self] at eq
      have f0 : (∑ i,p i*(c i-z*x i)^2)=0 := by linarith only [eq,f,sgn]
      have prod0 : z^2*(∑ i,p i*(1-(x i)^2))=0 := by linarith only [eq,f,sgn]
      have g0 := (mul_eq_zero.mp prod0).resolve_left (pow_ne_zero 2 zp.ne')
      have r₁ := (sum_eq_zero_iff_of_nonneg (fun j _ => n₁ j)).mp f0 i (mem_univ _)
      have c0 := (mul_eq_zero.mp r₁).resolve_left (hp i).ne'
      have r₂ := (sum_eq_zero_iff_of_nonneg (fun j _ => n₂ j)).mp g0 i (mem_univ _)
      have x0 := (mul_eq_zero.mp r₂).resolve_left (hp i).ne'
      refine ⟨?_,sub_eq_zero.mp (sq_eq_zero_iff.mp c0)⟩
      have ab := mul_eq_zero.mp (by linarith only [x0] : (x i+1)*(x i-1)=0)
      rcases ab with h|h <;> first | left; linarith | right; linarith
    · intro h
      have a i : p i*(c i-z*x i)^2=0 := by simp [(h i).2]
      have b i : p i*(1-(x i)^2)=0 := by rcases (h i).1 with h|h <;> rw [h] <;> ring
      simp only [a,b,sum_const_zero,mul_zero,add_zero] at eq; exact sub_eq_zero.mp eq
  refine ⟨eq,by linarith only [eq,f,sgn],ties,?_,?_,?_,?_,?_,?_⟩
  · intro e; have h := ties.mp e
    have pt i : p i*c i=2*z*(if x i=1 then p i else 0)-z*p i := by
      rw [(h i).2]; rcases (h i).1 with v|v <;> rw [v] <;> norm_num <;> ring
    simp_rw [pt,sum_sub_distrib,←mul_sum,mass,mul_one] at intercept
    dsimp only [a]; field_simp [zp.ne']; linarith only [intercept]
  · dsimp only [a]; positivity
  · dsimp only [a]; have one := (div_lt_one zp).mpr hz; linarith
  · dsimp only [a]; field_simp [zp.ne']; ring
  · ring
  · ring

end InformationTheory
