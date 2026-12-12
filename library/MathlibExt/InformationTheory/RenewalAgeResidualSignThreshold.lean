/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Finset

/-- **The span threshold for positive age-residual covariance at inspection.**
Use a finitely supported law of the interval containing a stationary inspection, already
weighted by length.
Its support lies between $l$ and $h$, both positive. Conditional on length, the inspection
splits the interval at a uniform fraction. The expected age-residual product divided by the
product of the means is at most $(l+h)^2/(6lh)$. Equality forces endpoint lengths and inspected
mean $2lh/(l+h)$. The endpoint mixture attains it, so positive covariance is possible
exactly for $h/l>2+\sqrt3$; a positive covariance is not automatic under length bias.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (uniform coordinates).
Proved here: the attainable age-residual covariance threshold for bounded renewal lengths.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem renewal_age_residual_sign_threshold (l h : ℝ) (lp : 0 < l) (lh : l < h) :
    let top := (l+h)^2/(6*l*h)
    let R := fun M N : ℝ => (N/6)/(M/2)^2
    (∀ x : ℝ,(∫ u in (0:ℝ)..1,x*u)=x/2 ∧ (∫ u in (0:ℝ)..1,x*(1-u))=x/2 ∧
      (∫ u in (0:ℝ)..1,(x*u)*(x*(1-u)))=x^2/6) ∧
    (∀ {ι : Type} [Fintype ι] (p x : ι → ℝ), (∑ i,p i)=1 → (∀ i,0<p i) →
      (∀ i,x i∈Set.Icc l h) → let M := ∑ i,p i*x i; let N := ∑ i,p i*x i^2
        R M N≤top ∧ (R M N=top ↔ M=2*l*h/(l+h) ∧ ∀ i,x i=l ∨ x i=h)) ∧
      (let p := l/(l+h); R ((1-p)*l+p*h) ((1-p)*l^2+p*h^2)=top) ∧
      (1<top ↔ 2+sqrt 3<h/l) := by
  intro top R; have hp := lp.trans lh; have sp := add_pos lp hp
  refine ⟨?_,?_,?_,?_⟩
  · intro x; rw [intervalIntegral.integral_const_mul,integral_id]
    have f u : x*(1-u)=x-x*u := by ring
    have g u : (x*u)*(x*(1-u))=x^2*u-x^2*u^2 := by ring
    simp_rw [g,f]; rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const]
    have lin (a : ℝ) : (∫ u in (0:ℝ)..1,a*u)=a/2 := by
      rw [intervalIntegral.integral_const_mul a (fun u : ℝ => u),integral_id]; norm_num; ring
    rw [lin x,lin (x^2),intervalIntegral.integral_const_mul,integral_pow]
    norm_num; ring; trivial
  · intro ι _ p x mass pp bd M N; let S := ∑ i,p i*((x i-l)*(h-x i))
    have non i : 0≤p i*((x i-l)*(h-x i)) := mul_nonneg (pp i).le
      (mul_nonneg (sub_nonneg.mpr (bd i).1) (sub_nonneg.mpr (bd i).2))
    have sn : 0≤S := sum_nonneg (fun i _ => non i)
    have ml : l≤M := by
      calc l = (∑ i,p i)*l := by rw [mass,one_mul]
           _ = ∑ i,p i*l := by rw [sum_mul]
           _ ≤ M := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bd i).1 (pp i).le)
    have mp := lp.trans_le ml
    have slack : S=(l+h)*M-N-l*h := by
      have row i : p i*((x i-l)*(h-x i))=(l+h)*(p i*x i)-p i*x i^2-(l*h)*p i := by ring
      dsimp only [S,M,N]; simp_rw [row,sum_sub_distrib,←mul_sum,mass]; ring
    have eq : (top-R M N)*(6*l*h*M^2)=((l+h)*M-2*l*h)^2+4*l*h*S := by
      dsimp only [top,R]; rw [slack]; field_simp; ring
    have den : 0<6*l*h*M^2 := by positivity
    have next := mul_nonneg (show 0≤4*l*h by positivity) sn
    have bdif := (mul_nonneg_iff_of_pos_right den).mp (eq ▸ add_nonneg (sq_nonneg _) next)
    refine ⟨sub_nonneg.mp bdif,⟨?_,?_⟩⟩
    · intro same; rw [same,sub_self,zero_mul] at eq
      have t : 4*l*h*S=0 := by linarith only [eq,sq_nonneg ((l+h)*M-2*l*h),next]
      have zero := (mul_eq_zero.mp t).resolve_left (by positivity)
      have sq : ((l+h)*M-2*l*h)^2=0 := by linarith only [eq,next,sq_nonneg ((l+h)*M-2*l*h)]
      have first := sub_eq_zero.mp (sq_eq_zero_iff.mp sq)
      refine ⟨(eq_div_iff sp.ne').mpr (by linarith only [first]),?_⟩; intro i
      have e := (sum_eq_zero_iff_of_nonneg (fun i _ => non i)).mp zero i (mem_univ i)
      have z := (mul_eq_zero.mp e).resolve_left (pp i).ne'
      rcases mul_eq_zero.mp z with z|z
      · exact Or.inl (sub_eq_zero.mp z)
      · exact Or.inr (sub_eq_zero.mp z).symm
    · rintro ⟨mean,ends⟩; have zero : S=0 := by
        apply sum_eq_zero; intro i _; rcases ends i with z|z <;> rw [z] <;> ring
      have first : (l+h)*M=2*l*h := by rw [mean]; field_simp
      rw [zero,first,sub_self] at eq
      have z := (mul_eq_zero.mp (eq.trans (by ring))).resolve_right den.ne'
      exact (sub_eq_zero.mp z).symm
  · dsimp only [R,top]; have eq : (1-l/(l+h))*l+l/(l+h)*h=2*l*h/(l+h) := by field_simp; ring
    rw [eq]; field_simp; ring
  · dsimp only [top]; rw [lt_div_iff₀ (by positivity),lt_div_iff₀ lp]
    have rs := sq_sqrt (by norm_num : (0:ℝ)≤3); have rn := sqrt_nonneg (3:ℝ)
    have pos : 0<h-(2-sqrt 3)*l := by
      have one : 1<sqrt (3:ℝ) := by nlinarith only [rs,rn]
      nlinarith only [lh,mul_pos lp (sub_pos.mpr one)]
    have fact : (l+h)^2-6*l*h=(h-(2+sqrt 3)*l)*(h-(2-sqrt 3)*l) := by linear_combination l^2*rs
    constructor
    · intro gt; exact sub_pos.mp (pos_of_mul_pos_left (fact ▸ (by linarith only [gt])) pos.le)
    · intro gt; linarith only [fact,mul_pos (sub_pos.mpr gt) pos]

end InformationTheory
