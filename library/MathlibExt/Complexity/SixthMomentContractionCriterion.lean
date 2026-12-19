/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Filter
open scoped Topology

/-- **A cubic cancellation and a quadratic discriminant characterize sixth-moment contraction.**
For a centered variance-one finite law let $m_j=E[X^j]$. At the critical noise scale
$1/\sqrt5$, the sixth-moment inequality for every affine test is equivalent to
$m_3=0$, $m_4\le5$, $m_6\le125$, and $9m_5^2\le15(5-m_4)(125-m_6)$.
The same equivalence holds for signed weights with these moment normalizations.
No symmetry is assumed. The formulation scales the two coefficients so the comparison
is $E[(a+bX)^6]\le(a^2+5b^2)^3$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.36(b–c), p. 277, which asks about even-order
hypercontractivity under vanishing odd moments and bounds on even moments. The complete
sixth-order criterion for a centered variance-one finite law, and its algebraic extension to
normalized signed weights, including nonzero fifth moments and the degenerate endpoints, is
proved here. -/
theorem sixth_moment_contraction_criterion {I : Type*} [Fintype I] (w x : I → ℝ)
    (mass : ∑ i, w i = 1) (mean : ∑ i, w i * x i = 0) (var : ∑ i, w i * (x i) ^ 2 = 1) :
    let m := fun j : ℕ => ∑ i,w i*(x i)^j
    (∀ a b : ℝ, (∑ i,w i*(a+b*x i)^6)≤(a^2+5*b^2)^3) ↔
      m 3=0 ∧ m 4≤5 ∧ m 6≤125 ∧ 9*(m 5)^2≤15*(5-m 4)*(125-m 6) := by
  intro m
  let A := 15*(5-m 4); let B := -6*m 5; let C := 125-m 6
  have poly a b : (a^2+5*b^2)^3-(∑ i,w i*(a+b*x i)^6)=
      -20*m 3*a^3*b^3+b^4*(A*a^2+B*a*b+C*b^2) := by
    have term i : w i*(a+b*x i)^6=w i*a^6+w i*x i*(6*a^5*b)+w i*x i^2*(15*a^4*b^2)+
        w i*x i^3*(20*a^3*b^3)+w i*x i^4*(15*a^2*b^4)+w i*x i^5*(6*a*b^5)+w i*x i^6*b^6 := by ring
    rw [sum_congr rfl (fun i _ => term i)]; simp_rw [sum_add_distrib,← sum_mul,mass,mean,var]
    dsimp [A,B,C,m]; ring
  constructor
  · intro h
    have loc (t : ℝ) : 0≤ -20*m 3*t^3+A*t^2+B*t+C := by
      have z := sub_nonneg.mpr (h t 1); rw [poly] at z; linarith only [z]
    have three : m 3=0 := by
      let f := fun t : ℝ => -20*m 3+A*t+B*t^2+C*t^3
      have cont : Continuous f := by dsimp [f]; fun_prop
      have sign t (nz : t≠0) : 0≤t*f t := by
        have z := mul_nonneg (pow_nonneg (sq_nonneg t) 2) (loc (1/t))
        have e : (t^2)^2*(-20*m 3*(1/t)^3+A*(1/t)^2+B*(1/t)+C)=t*f t := by
          dsimp [f]; field_simp
        rwa [e] at z
      have left : ∀ᶠ t in 𝓝[<] (0:ℝ), t<0 := self_mem_nhdsWithin
      have right : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
      have l : f 0≤0 := le_of_tendsto ((cont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (0:ℝ)))) (left.mono fun t ht =>
          nonpos_of_mul_nonneg_right (sign t ht.ne) ht)
      have r : 0≤f 0 := ge_of_tendsto ((cont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))) (right.mono fun t ht =>
          nonneg_of_mul_nonneg_right (sign t ht.ne') ht)
      dsimp [f] at l r; linarith
    have quad t : 0≤A*(t*t)+B*t+C := by have z := loc t; rw [three] at z; nlinarith
    have disc := discrim_le_zero quad; dsimp [discrim] at disc
    have cpos := quad 0
    have apos : 0≤A := by
      have con : Continuous (fun t : ℝ => A+B*t+C*t^2) := by fun_prop
      have right : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
      have lim := (con.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0≤A+B*t+C*t^2 := right.mono fun t ht => by
        have e := mul_nonneg (sq_nonneg t) (quad (1/t))
        have id : t^2*(A*(1/t*(1/t))+B*(1/t)+C)=A+B*t+C*t^2 := by field_simp
        rwa [id] at e
      simpa using ge_of_tendsto lim hh
    dsimp [A,B,C] at *; exact ⟨three,by linarith,by linarith,by nlinarith only [disc]⟩
  · rintro ⟨three,h4,h6,det⟩ a b; apply sub_nonneg.mp; rw [poly,three]
    have apos : 0≤A := by dsimp [A]; linarith
    have cpos : 0≤C := by dsimp [C]; linarith
    have d : B^2≤4*A*C := by dsimp [A,B,C]; nlinarith only [det]
    have q : 0≤A*a^2+B*a*b+C*b^2 := by
      by_cases z : A=0
      · rw [z] at d ⊢; have bz : B=0 := by nlinarith [sq_nonneg B]
        rw [bz]; simpa only [zero_mul,zero_add] using mul_nonneg cpos (sq_nonneg b)
      · apply nonneg_of_mul_nonneg_right (a := 4*A) _ (by positivity)
        nlinarith only [sq_nonneg (2*A*a+B*b),mul_nonneg (sub_nonneg.mpr d) (sq_nonneg b)]
    nlinarith only [mul_nonneg (sq_nonneg (b^2)) q]

end MathlibExt.Complexity
