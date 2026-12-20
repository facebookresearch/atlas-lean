/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

namespace InformationTheory

open Real Finset
open scoped InnerProductSpace

/-- **Le Cam divergence gives the two-point quadratic Bayes risk.**
Choose two parameter values $u,v$ in a real inner product space with equal prior weights.
Their observation laws $p,q$ are on one finite alphabet. With squared-norm loss, the posterior
mean attains the minimum average risk $\|u-v\|^2(1-L)/4$, where
$L=\frac12\sum_x (p_x-q_x)^2/(p_x+q_x)$ and a common zero contributes zero. This minimum is
at least $\|u-v\|^2(1-\mathrm{TV}(p,q))/4$. Values of the estimator at impossible observations
do not affect the risk.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §31.1, Remark 31.1, p. 595, and (7.7), p. 117. For Euclidean parameters the
remark gives the posterior mean, its two-point quadratic Bayes risk and the total variation
lower bound. Here these formulas are proved for finite observations and parameters in any real
inner product space.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_point_quadratic_bayes {X E : Type*} [Fintype X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :
    let risk := fun h : X → E => (∑ x, (p x*‖h x-u‖^2+q x*‖h x-v‖^2))/2
    let h := fun x => (p x/(p x+q x)) • u + (q x/(p x+q x)) • v
    let L := ∑ x, (p x-q x)^2/(2*(p x+q x))
    let t := (∑ x, |p x-q x|)/2
    IsLeast (Set.range risk) (risk h) ∧ risk h = ‖u-v‖^2*(1-L)/4 ∧
      ‖u-v‖^2*(1-t)/4 ≤ risk h := by
  intro risk h L t
  let k := fun x => p x*q x/(p x+q x)
  have row x (w : E) : p x*‖w-u‖^2+q x*‖w-v‖^2 =
      (p x+q x)*‖w-h x‖^2+k x*‖u-v‖^2 := by
    by_cases z : p x+q x=0
    · have a : p x=0 := by linarith [hp x,hq x]
      have b : q x=0 := by linarith [hp x,hq x]
      simp [a,b,k]
    dsimp only [h,k]
    simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_add_left,
      inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm v u,
      real_inner_comm u w,real_inner_comm v w]
    field_simp [z]; ring
  have opt : risk h = (∑ x, k x)*‖u-v‖^2/2 := by
    dsimp only [risk]; simp_rw [row]; simp [← sum_mul]
  have lower x (w : E) : k x*‖u-v‖^2 ≤ p x*‖w-u‖^2+q x*‖w-v‖^2 := by
    rw [row]; exact le_add_of_nonneg_left (mul_nonneg (add_nonneg (hp x) (hq x)) (sq_nonneg _))
  have identity x : 4*k x = (p x+q x)-(p x-q x)^2/(p x+q x) := by
    by_cases z : p x+q x=0
    · simp [k,z]
    · dsimp only [k]; field_simp; ring
  have upper x : (p x-q x)^2/(p x+q x) ≤ |p x-q x| := by
    by_cases z : p x+q x=0
    · simp [z]
    have pos := lt_of_le_of_ne (add_nonneg (hp x) (hq x)) (Ne.symm z)
    rw [div_le_iff₀ pos,← sq_abs,sq]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [hp x],by linarith [hq x]⟩
  have ll : 2*L = ∑ x, (p x-q x)^2/(p x+q x) := by
    dsimp only [L]; rw [mul_sum]; apply sum_congr rfl; intro x _
    by_cases h : p x+q x=0 <;> simp [h,div_mul_eq_div_div]; ring
  have e := sum_congr (s₁ := univ) rfl (fun x _ => identity x)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,pn,qn,← ll] at e
  have tv : 2*L ≤ 2*t := by
    rw [ll]; dsimp only [t]; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    exact sum_le_sum fun x _ => upper x
  refine ⟨⟨⟨h,rfl⟩,?_⟩,by rw [opt]; nlinarith [congrArg (fun a => a*‖u-v‖^2) e],?_⟩
  · rintro _ ⟨w,rfl⟩; rw [opt,sum_mul]
    exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => lower x (w x)) (by norm_num)
  · rw [opt]; nlinarith [congrArg (fun a => a*‖u-v‖^2) e,
      mul_nonneg (sub_nonneg.mpr tv) (sq_nonneg ‖u-v‖)]

end InformationTheory
