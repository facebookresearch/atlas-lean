/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Finset

/-- **A duel and a top-of-three rank recover both slopes of two linearly tilted score laws.**
On a common uniform-reference rank scale, the two continuous score densities are
$1+a(1-2u)$ and $1+b(1-2u)$ for $0\le u\le1$, with $a,b\in[-1,1]$. A fresh first-class
score beats one independent second-class score with probability $x$ and beats both of two
independent second-class scores with probability $y$. Away from $x=1/2$ the slopes are
$b=5[(y-1/3)/(x-1/2)-1]$ and $a=b-6(x-1/2)$; keeping both in range is sufficient. At
$x=1/2$ the pair fits precisely when $y=1/3$ and the slopes agree, with no calibration of
the common slope. Strictly increasing common changes of the physical score scale preserve
both rank observations.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.1, p. 278, defines the area under the testing curve. Proved here:
the joint slope and feasibility test for the one-versus-one and one-versus-two rank readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem top_three_rank_slope_calibration (x y a b : ℝ) :
    let R := fun (k : ℕ) => ∫ t in (0:ℝ)..1,(t+b*t*(1-t))^k*(1+a*(1-2*t))
    let B := 5*((y-1/3)/(x-1/2)-1); let A := B-6*(x-1/2)
    (a∈Set.Icc (-1:ℝ) 1 ∧ b∈Set.Icc (-1:ℝ) 1 ∧ R 1=x ∧ R 2=y) ↔
      (x=1/2 ∧ y=1/3 ∧ a=b ∧ b∈Set.Icc (-1:ℝ) 1) ∨
      (x≠1/2 ∧ A∈Set.Icc (-1:ℝ) 1 ∧ B∈Set.Icc (-1:ℝ) 1 ∧ a=A ∧ b=B) := by
  intro R B A
  have poly (c : ℕ → ℝ) (n : ℕ) : (∫ t in (0:ℝ)..1,∑ i∈range n,c i*t^i)=
      ∑ i∈range n,c i/((i:ℝ)+1) := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (by fun_prop : Continuous
      (fun t : ℝ => c i*t^i)).intervalIntegrable _ _)]
    apply sum_congr rfl; intro j _
    rw [intervalIntegral.integral_const_mul,integral_pow]; simp [div_eq_mul_inv]
  have one : R 1=1/2+(b-a)/6 := by
    let c := fun i : ℕ =>
      if i=1 then (1+b)*(1+a) else if i=2 then -b*(1+a)-2*a*(1+b)
      else if i=3 then 2*a*b else 0
    have id t : (t+b*t*(1-t))^1*(1+a*(1-2*t))=∑ i∈range 4,c i*t^i := by
      simp [c,sum_range_succ]; ring
    dsimp only [R]; simp_rw [id]; rw [poly]; norm_num [sum_range_succ,c]; ring
  have two : R 2=1/3+(b-a)*(1/6+b/30) := by
    let c := fun i : ℕ =>
      if i=2 then (1+b)^2*(1+a)
      else if i=3 then -2*b*(1+b)*(1+a)-2*a*(1+b)^2
      else if i=4 then b^2*(1+a)+4*a*b*(1+b) else if i=5 then -2*a*b^2 else 0
    have id t : (t+b*t*(1-t))^2*(1+a*(1-2*t))=∑ i∈range 6,c i*t^i := by
      simp [c,sum_range_succ]; ring
    dsimp only [R]; simp_rw [id]; rw [poly]; norm_num [c,sum_range_succ]; ring
  rw [one,two]; constructor
  · rintro ⟨ar,br,m,t⟩; by_cases e : x=1/2
    · have ab : a=b := by linarith only [m,e]
      rw [ab] at t; exact Or.inl ⟨e,by linarith only [t],ab,br⟩
    · right; have nz := sub_ne_zero.mpr e
      have aux : (y-1/3)/(x-1/2)=1+b/5 := (div_eq_iff nz).mpr (by
        linear_combination -t+(1+b/5)*m)
      have eq : b=B := by dsimp only [B]; rw [aux]; ring
      have ea : a=A := by dsimp only [A]; rw [←eq]; linarith only [m]
      exact ⟨e,ea ▸ ar,eq ▸ br,ea,eq⟩
  · rintro (⟨rfl,rfl,rfl,br⟩|⟨ne,ar,br,rfl,rfl⟩)
    · exact ⟨br,br,by ring,by ring⟩
    · refine ⟨ar,br,?_,?_⟩
      · dsimp only [A]; ring
      · have v := div_mul_cancel₀ (y-1/3) (sub_ne_zero.mpr ne)
        dsimp only [A,B]; linarith only [v]

end InformationTheory
