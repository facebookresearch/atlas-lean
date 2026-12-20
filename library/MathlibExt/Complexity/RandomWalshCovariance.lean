/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory BigOperators

/-- **At common bias, distinct random Walsh coefficients have zero covariance.**
At each of the $2^n$ cube inputs sample a Bernoulli entry, with pairwise independent
entries and possibly different means $p_x$. The covariance at frequencies $S,T$ is
$2^{-2n}\sum_x p_x(1-p_x)\chi_S(x)\chi_T(x)$. In particular a common bias $p$ makes
distinct coefficients uncorrelated and gives every coefficient variance $2^{-n}p(1-p)$.
This is an assertion of uncorrelatedness, not independence of coefficients.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.1, p. 163, in the independently p-biased truth-table model of
Proposition 6.1, p. 143. The exercise asks for each coefficient variance. The covariance formula
for independent entries with arbitrary Bernoulli parameters, and the diagonal specialization,
are proved here. -/
theorem random_walsh_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (X : BoolCube n → Ω → ℝ) (hm : ∀ x, Measurable (X x))
    (hb : ∀ x ω, X x ω = 0 ∨ X x ω = 1) (ind : ∀ x y, x ≠ y → IndepFun (X x) (X y) μ) :
    let p := fun x => ∫ ω, X x ω ∂μ
    let c := fun S ω => boolFourierCoeff n (fun x => X x ω) S
    (∀ S T, cov[c S,c T; μ] = (∑ x, p x * (1-p x) * cubeChi n S x * cubeChi n T x) / (2^n)^2) ∧
      (∀ a, (∀ x, p x = a) → ∀ S T, cov[c S,c T; μ] = if S=T then a*(1-a)/2^n else 0) := by
  intro p c; have mem x : MemLp (X x) 2 μ := MemLp.of_bound (hm x).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rcases hb x ω with h|h <;> simp [h])
  have diag x : cov[X x,X x;μ]=p x*(1-p x) := by
    rw [covariance_eq_sub (mem x) (mem x)]
    have eq : X x * X x = X x := by funext ω; rcases hb x ω with h|h <;> simp [Pi.mul_apply,h]
    rw [eq]; dsimp only [p]; ring
  let b S x := cubeChi n S x / (2:ℝ)^n
  have form S : c S=fun ω => ∑ x,b S x*X x ω := by
    funext ω; rw [show c S ω = _ from boolFourierCoeff_eq_sum_div_two_pow ..,sum_div]
    exact sum_congr rfl fun x _ => by dsimp only [b]; ring
  have val S T : cov[c S,c T;μ]= (∑ x,p x*(1-p x)*cubeChi n S x*cubeChi n T x)/(2^n)^2 := by
    rw [form,form,
      covariance_fun_sum_fun_sum (fun x => (mem x).const_mul _) (fun y => (mem y).const_mul _),
      sum_div]
    apply sum_congr rfl; intro x _; simp_rw [covariance_const_mul_left,covariance_const_mul_right]
    rw [sum_eq_single x,diag]; · dsimp only [b]; ring
    · intro y _ ne; simp [(ind x y ne.symm).covariance_eq_zero (mem x) (mem y)]
    · simp
  refine ⟨val,?_⟩; intro a ha S T; rw [val]
  simp_rw [ha,mul_assoc,← mul_sum,sum_cubeChi_mul_cubeChi_eq_ite]
  split_ifs <;> field_simp; ring

end BooleanCube
