/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset Real

/-- **The skew-corrected fourth-moment deficit measures distance to two roots.**
For a finite law of mean zero, variance one and third moment $m$, put $r_\pm=(m\pm\sqrt{m^2+4})/2$.
The fourth moment minus $1+m^2$ equals the mean of $(X-r_-)^2(X-r_+)^2$. It bounds the mean
fourth power of the distance to the nearer root and vanishes exactly when every positive-mass
score lies at one of the roots.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 9.1, p. 248, compares a fourth moment with the square of a
second moment. The third-moment correction, the exact residual identity and its quantitative
distance-to-roots consequence for centered unit-variance finite laws are proved here. -/
theorem two_root_fourth_moment_defect {I : Type*} [Fintype I] (p x : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (mean : ∑ i, p i * x i = 0)
    (var : ∑ i, p i * x i ^ 2 = 1) :
    let m := ∑ i,p i*x i^3
    let r := (m-sqrt (m^2+4))/2
    let s := (m+sqrt (m^2+4))/2
    let d := (∑ i,p i*x i^4)-1-m^2
    d = ∑ i,p i*((x i-r)*(x i-s))^2 ∧ (∑ i,p i*(min |x i-r| |x i-s|)^4) ≤ d ∧
      (d=0 ↔ ∀ i, 0 < p i → x i=r ∨ x i=s) := by
  classical
  intro m r s d
  have rt := sq_sqrt (show 0 ≤ m^2+4 by positivity)
  have factor y : (y-r)*(y-s)=y^2-m*y-1 := by dsimp [r,s]; nlinarith only [rt]
  have ex i : p i*((x i-r)*(x i-s))^2 = p i*x i^4-(p i*x i^3)*(2*m)+
      (p i*x i^2)*(m^2-2)+(p i*x i)*(2*m)+p i := by rw [factor]; ring
  have exactD : d=∑ i,p i*((x i-r)*(x i-s))^2 := by
    simp_rw [ex,sum_add_distrib,sum_sub_distrib,←sum_mul,mass,mean,var]; dsimp [d,m]; ring
  refine ⟨exactD,?_,?_⟩
  · rw [exactD]; apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (hp i)
    let a := |x i-r|; let b := |x i-s|
    have n : 0 ≤ min a b := le_min (abs_nonneg _) (abs_nonneg _)
    have h := mul_le_mul (min_le_left a b) (min_le_right a b) n (abs_nonneg _)
    calc (min a b)^4 = (min a b*min a b)^2 := by ring
         _ ≤ (a*b)^2 := by gcongr
         _ = _ := by dsimp [a,b]; rw [mul_pow,sq_abs,sq_abs,mul_pow]
  · rw [exactD,sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)]
    constructor
    · intro h i pos; have e := (mul_eq_zero.mp (h i (mem_univ _))).resolve_left pos.ne'
      simpa [mul_eq_zero,sub_eq_zero] using (sq_eq_zero_iff.mp e)
    · intro h i _; by_cases z : p i=0
      · simp [z]
      · rcases h i (lt_of_le_of_ne (hp i) (Ne.symm z)) with a|a <;> simp [a]

end MathlibExt.Probability
