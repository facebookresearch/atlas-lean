/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset MeasureTheory Real

/-- **The exact Fisher-information deficit of a binned unit-scale logistic location,
measuring shifts in scale units.**
Specify ordered cutpoints by their baseline cumulative probabilities, from zero to one. A
location shift changes the cumulative odds by the same multiplicative factor at every cut.
For a bin of mass $p$ the contribution lost through binning is $p^3/3$. With $n$ bins the
maximum retained information is $(1-1/n^2)/3$, attained precisely at equal probability cuts.
The additional loss for irregular spacing has an exact nonnegative weighted-square formula.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.46, p. 184 (information lost by processing a smooth observation).
Proved here: the exact deficit, optimal cut probabilities, and irregular-spacing penalty.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem logistic_bin_information_deficit (n : ℕ) (hn : 0 < n) (b : ℕ → ℝ)
    (lo : b 0 = 0) (hi : b n = 1) (inc : ∀ i < n, b i < b (i + 1)) :
    let p := fun i => b (i+1)-b i; let h : ℝ := 1/n
    let F := fun u t : ℝ => u/(u+(1-u)*exp t)
    let d := fun i => deriv (fun t => F (b (i+1)) t-F (b i) t) 0
    let J := ∑ i∈range n,d i^2/p i
    let full := ∫ u in (0:ℝ)..1,(2*u-1)^2
    (∀ i<n,d i=p i*(b i+b (i+1)-1)) ∧ full=1/3 ∧
      full-J=(∑ i∈range n,p i^3)/3 ∧ (1-h^2)/3-J=
      (∑ i∈range n,(p i-h)^2*(p i+2*h))/3 ∧
      J≤(1-h^2)/3 ∧ (J=(1-h^2)/3 ↔ ∀ i<n,p i=h) := by
  intro p h F d J full
  have df u : HasDerivAt (F u) (-u*(1-u)) 0 := by
    have den : u+(1-u)*exp 0≠0 := by simp
    convert (hasDerivAt_const (0:ℝ) u).div
      (((hasDerivAt_exp 0).const_mul (1-u)).const_add u) den using 1
    simp
  have slope i : d i=p i*(b i+b (i+1)-1) := by
    change deriv (F (b (i+1))-F (b i)) 0=_; rw [((df _).sub (df _)).deriv]; dsimp only [p]; ring
  have fullI : full=1/3 := by
    dsimp only [full]; simp_rw [show ∀ u : ℝ,(2*u-1)^2=4*u^2-4*u+1 by intro u; ring]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    norm_num
  have mass : ∑ i∈range n,p i=1 := by dsimp only [p]; rw [sum_range_sub,hi,lo]; ring
  let G := fun u : ℝ => 4*u^3/3-2*u^2+u
  have localI i (e : i∈range n) : d i^2/p i+p i^3/3=G (b (i+1))-G (b i) := by
    rw [slope]; have nz : p i≠0 := (sub_pos.mpr (inc i (mem_range.mp e))).ne'
    field_simp [nz]; dsimp only [G,p]; ring
  have gap : full-J=(∑ i∈range n,p i^3)/3 := by
    have z := Finset.sum_congr (show range n=range n from rfl) localI
    rw [sum_add_distrib,←sum_div,sum_range_sub (fun i => G (b i)),lo,hi] at z
    dsimp only [G] at z; rw [fullI]; dsimp only [J]; linarith only [z]
  have hp : 0<h := by dsimp only [h]; positivity
  have k : (n:ℝ)*h=1 := by dsimp only [h]; field_simp
  have pen : (1-h^2)/3-J=(∑ i∈range n,(p i-h)^2*(p i+2*h))/3 := by
    have row i : (p i-h)^2*(p i+2*h)=p i^3-3*h^2*p i+2*h^3 := by ring
    simp_rw [row]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,mass,sum_const,card_range,nsmul_eq_mul]
    rw [fullI] at gap; linear_combination gap-(2*h^2/3)*k
  have non i (e : i∈range n) : 0≤(p i-h)^2*(p i+2*h) :=
    mul_nonneg (sq_nonneg _) (by have z : 0<p i := sub_pos.mpr (inc i (mem_range.mp e)); positivity)
  have nn := Finset.sum_nonneg non
  refine ⟨fun i _ => slope i,fullI,gap,pen,by linarith only [nn,pen],⟨?_,?_⟩⟩
  · intro eq i lt; rw [eq,sub_self] at pen
    have ss : ∑ i∈range n,(p i-h)^2*(p i+2*h)=0 := by linarith only [pen]
    have z := (sum_eq_zero_iff_of_nonneg non).mp ss i (mem_range.mpr lt)
    have pp : 0<p i := sub_pos.mpr (inc i lt)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_right (by positivity)))
  · intro eq; have z : ∑ i∈range n,(p i-h)^2*(p i+2*h)=0 := by
      apply sum_eq_zero; intro i e; rw [eq _ (mem_range.mp e),sub_self]; ring
    linarith only [pen,z]

end InformationTheory
