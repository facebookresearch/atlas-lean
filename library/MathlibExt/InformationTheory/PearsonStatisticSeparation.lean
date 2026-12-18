/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace InformationTheory

open Finset

/-- **Pearson divergence as optimal statistic separation.** For probability laws $p,q$ on a
finite alphabet, assume $p$ vanishes wherever $q$ does. Write $C=\sum_x(p_x-q_x)^2/q_x$,
counting common zeros as zero. Among all real statistics $g$, the largest squared difference
of means divided by the variance under $q$ is $C$, taking a zero-variance quotient as zero.
Also $C$ is the maximum of $2E_p g-E_q[g^2]-1$. Both maxima are attained by the likelihood
ratio $g=p/q$ on the support of $q$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §7.13, Example 7.4, (7.90)–(7.91), p. 149, for the two variational identities.
For finite laws with $p\ll q$, attainment of both maxima by the likelihood ratio is proved here,
taking a quotient with zero variance to be zero.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pearson_statistic_separation {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1)
    (ac : ∀ x, q x = 0 → p x = 0) :
    let E := fun (w g : X → ℝ) => ∑ x, w x * g x
    let V := fun g : X → ℝ => E q (fun x => (g x - E q g)^2)
    let r := fun x => p x / q x
    let C := ∑ x, (p x-q x)^2/q x
    let sep := fun g => (E p g-E q g)^2 / V g
    let quad := fun g : X → ℝ => 2*E p g-E q (fun x => (g x)^2)-1
    (∀ x, 0 ≤ r x) ∧ sep r = C ∧ quad r = C ∧ (∀ g, sep g ≤ C) ∧ ∀ g, quad g ≤ C := by
  classical
  intro E V r C sep quad
  have mulr x : q x*r x = p x := by
    by_cases h : q x = 0
    · simp [h,ac x h]
    · exact mul_div_cancel₀ _ h
  have vr (x) : q x*(r x-1)^2 = (p x-q x)^2/q x := by
    by_cases h : q x = 0
    · simp [h]
    · dsimp [r]; field_simp
  have er : E q r = 1 := by dsimp only [E]; simp_rw [mulr]; exact pn
  have vrr : V r = C := by dsimp only [V,E,C]; change (∑ x, q x*(r x-E q r)^2) = _; simp [er,vr]
  have c0 : 0 ≤ C := sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hq _)
  have cov (g : X → ℝ) : E q (fun x => (r x-1)*(g x-E q g)) = E p g-E q g := by
    have tm x : q x*((r x-1)*(g x-E q g)) = p x*g x-q x*g x-(p x-q x)*E q g := by
      linear_combination (g x-E q g)*(mulr x)
    dsimp only [E] at tm ⊢; simp_rw [tm]
    simp only [sum_sub_distrib,← sum_mul,pn,qn,sub_self,zero_mul,sub_zero]
  have cmean : E p r-E q r = C := by
    rw [← cov,er]; dsimp only [E,C]; simp_rw [← sq,vr]
  have chi (g) (t : ℝ) : 0 ≤ C-2*t*(E p g-E q g)+t^2*V g := by
    have nz := sum_nonneg (s := univ) fun x _ =>
      mul_nonneg (hq x) (sq_nonneg ((r x-1)-t*(g x-E q g)))
    have atom (x) : q x*((r x-1)-t*(g x-E q g))^2 = (p x-q x)^2/q x -
        (2*t)*(q x*((r x-1)*(g x-E q g))) + t^2*(q x*(g x-E q g)^2) := by rw [← vr]; ring
    simp_rw [atom] at nz; rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at nz
    change 0 ≤ C-2*t*E q (fun x => (r x-1)*(g x-E q g))+t^2*V g at nz; rwa [cov] at nz
  have joint (g) : C - quad g = ∑ x, q x*(r x-g x)^2 := by
    have term x : q x*(r x-g x)^2 = (p x-q x)^2/q x - 2*(p x*g x) + q x*(g x)^2 + 2*p x-q x := by
      rw [← vr]; linear_combination (2*r x-2*g x+2-2*r x)*(mulr x)
    simp_rw [term]; dsimp [quad,E,C]
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,← mul_sum,pn,qn]; ring
  refine ⟨fun x => div_nonneg (hp _) (hq _),?_,?_,?_,?_⟩
  · dsimp only [sep]; rw [vrr,cmean]; by_cases h : C=0 <;> simp [h,pow_two]
  · have h := joint r; simp at h; linarith
  · intro g; dsimp only [sep]; by_cases z : V g = 0
    · simp [z,c0]
    have vp := lt_of_le_of_ne
      (show 0 ≤ V g from sum_nonneg fun x _ => mul_nonneg (hq _) (sq_nonneg _)) (Ne.symm z)
    have h := chi g ((E p g-E q g)/V g); apply (div_le_iff₀ vp).mpr; field_simp at h; nlinarith
  · intro g; have h := joint g
    linarith [sum_nonneg (s := univ) fun x _ => mul_nonneg (hq x) (sq_nonneg (r x-g x))]

end InformationTheory
