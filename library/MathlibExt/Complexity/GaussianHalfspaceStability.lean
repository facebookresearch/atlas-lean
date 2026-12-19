/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.StdGaussianHyperplane
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real MeasureTheory ProbabilityTheory WithLp
open MathlibExt.Probability.Distributions.StdGaussianHyperplane

/-- **Gaussian stability of a homogeneous halfspace test.**
Apply the same sign-valued threshold to two $r$-correlated standard Gaussian vectors in
$n$ dimensions, for $-1\le r\le1$. The threshold is a halfspace through zero specified by
a real unit normal, with either convention on its boundary. The expected product of the
two responses is $1-2\arccos(r)/\pi$. The vectors are formed from two independent blocks
of a standard Gaussian: the second input is $r$ times the first plus independent noise
scaled by $\sqrt{1-r^2}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Corollary 11.20, p. 332. -/
theorem gaussian_halfspace_stability (n : ℕ) (w : Fin n → ℝ) (unit : ∑ i, w i ^ 2 = 1)
    (r : Set.Icc (-1 : ℝ) 1) (closed : Bool) :
    let test := fun z : Fin n → ℝ =>
      if (if closed then 0 ≤ ∑ i, w i*z i else 0 < ∑ i, w i*z i) then (1:ℝ) else -1
    (∫ g : EuclideanSpace ℝ (Bool × Fin n), test (fun i => g (false,i)) *
      test (fun i => (r:ℝ)*g (false,i)+sqrt (1-(r:ℝ)^2)*g (true,i)) ∂stdGaussian _) =
      1-2*arccos r/π := by
  classical
  intro test; let μ := stdGaussian (EuclideanSpace ℝ (Bool × Fin n))
  let c := sqrt (1-(r:ℝ)^2)
  have cs : c^2=1-(r:ℝ)^2 := by
    apply sq_sqrt; have H := mul_nonneg (sub_nonneg.mpr r.property.2)
      (show 0 ≤ 1+(r:ℝ) by linarith [r.property.1])
    nlinarith
  let u : (EuclideanSpace ℝ (Bool × Fin n)) := toLp 2 fun j => if j.1 then 0 else w j.2
  let v : (EuclideanSpace ℝ (Bool × Fin n)) := toLp 2 fun j => if j.1 then c*w j.2 else (r:ℝ)*w j.2
  have un : ‖u‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]; simp [u,Fintype.sum_prod_type,unit]
  have vn : ‖v‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]; simp [v,Fintype.sum_prod_type,mul_pow,
      ← mul_sum,unit,cs]
  have uv : inner ℝ u v=(r:ℝ) := by
    rw [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ i,(c*w i)*0) + (∑ i,((r:ℝ)*w i)*w i) = r
    simp only [mul_zero,sum_const_zero,zero_add,mul_assoc, ← sq, ← mul_sum,unit,mul_one]
  have I (g : EuclideanSpace ℝ (Bool × Fin n)) : inner ℝ u g=∑ i,w i*g (false,i) := by
    rw [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_bool]; simp [u,mul_comm]
  have J (g : EuclideanSpace ℝ (Bool × Fin n)) :
      inner ℝ v g=∑ i,w i*((r:ℝ)*g (false,i)+c*g (true,i)) := by
    rw [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_bool]; simp only [v,
      ite_true,Bool.false_eq_true,ite_false,Real.inner_apply]
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  let D := {g : (EuclideanSpace ℝ (Bool × Fin n)) | (0 ≤ inner ℝ u g) ≠ (0 ≤ inner ℝ v g)}
  have dm : MeasurableSet D := measurableSet_sign_ne (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)
  have realD : μ.real D=arccos r/π := by
    rw [measureReal_def]; change (stdGaussian (EuclideanSpace ℝ (Bool × Fin n)) _).toReal=_
    rw [stdGaussian_sign_ne un vn,uv,ENNReal.toReal_ofReal (div_nonneg (arccos_nonneg _) pi_pos.le)]
  have L : ∀ᵐ g ∂μ, inner ℝ u g≠0 := (ae_iff.mpr (by simpa using stdGaussian_inner_eq_zero un))
  have R : ∀ᵐ g ∂μ, inner ℝ v g≠0 := (ae_iff.mpr (by simpa using stdGaussian_inner_eq_zero vn))
  let ind := D.indicator (fun _ => (1:ℝ))
  have rewriteTest : (∫ g : (EuclideanSpace ℝ (Bool × Fin n)), test (fun i => g (false,i))*
      test (fun i => (r:ℝ)*g (false,i)+c*g (true,i)) ∂μ) = ∫ g,1-2*ind g ∂μ := by
    apply integral_congr_ae; filter_upwards [L,R] with g gu gv
    have value (a b : ℝ) (ha : a≠0) (hb : b≠0) :
        (if (if closed then 0≤a else 0<a) then (1:ℝ) else -1)*
          (if (if closed then 0≤b else 0<b) then 1 else -1) =
          1-2*(if (0≤a) ≠ (0≤b) then 1 else 0) := by
      have A : 0 < a ↔ 0 ≤ a := ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm ha)⟩
      have B : 0 < b ↔ 0 ≤ b := ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hb)⟩
      simp only [A,B,ite_self]; by_cases l : 0≤a <;> by_cases h : 0≤b <;> norm_num [l,h]
    simpa only [test,ind,D,Set.indicator,Set.mem_ofPred_eq,I g,J g] using value _ _ gu gv
  rw [rewriteTest,integral_sub (integrable_const _)
    (((integrable_const (1:ℝ)).indicator dm).const_mul _),
    integral_const_mul]; change _-2*(∫ g, D.indicator (fun _ => (1:ℝ)) g ∂μ)=_
  rw [integral_indicator_const _ dm,realD]; simp; ring

end MathlibExt.Complexity
