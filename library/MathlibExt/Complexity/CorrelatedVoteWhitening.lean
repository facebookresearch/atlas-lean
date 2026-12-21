/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Matrix Real Finset

/-- **Correlated sign pairs have an exact whitened third-moment factor.**
For two unbiased signs of correlation $r$ in $(-1,1)$ the covariance matrix has diagonal
one and off-diagonal $r$. A weight $w$ multiplies both signs. The mean cube of their
Mahalanobis length is $|w|^3\sqrt{2}(1/\sqrt{1+r}+1/\sqrt{1-r})$. For weights whose
squares sum to one, the corresponding sum of third moments is at most this common factor
times the maximum permitted absolute weight.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.33(a–c), p. 138, which asks for the inverse covariance, its
quadratic form on paired signs, and the use of a multivariate Berry–Esseen theorem for threshold
stability. The exact third-moment factor and a bound using the largest weight are proved here;
the multivariate Berry–Esseen theorem itself is not claimed. -/
theorem correlated_vote_whitening (r : ℝ) (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    let cov : Matrix (Fin 2) (Fin 2) ℝ := !![1,r;r,1]
    let Q := fun x y : ℝ => dotProduct ![x,y] (cov⁻¹ *ᵥ ![x,y])
    let s := fun b : Bool => if b then (1:ℝ) else -1
    let C := sqrt 2*(1/sqrt (1+r)+1/sqrt (1-r))
    let M := fun w : ℝ => ∑ a : Bool, ∑ b : Bool,
      (if a=b then (1+r)/4 else (1-r)/4)*(sqrt (Q (w*s a) (w*s b)))^3
    cov⁻¹ = (1/(1-r^2)) • !![1,-r;-r,1] ∧ (∀ w, M w = C*|w|^3) ∧
      ∀ {I : Type} [Fintype I] (w : I → ℝ) (ε : ℝ), (∀ i, |w i|≤ε) →
        (∑ i,w i^2)=1 → (∑ i,M (w i)) ≤ C*ε := by
  intro cov Q s C M; have plus : 0<1+r := by linarith [hr.1]
  have minus : 0 < 1-r := sub_pos.mpr hr.2
  have pos : 0<1-r^2 := by nlinarith only [mul_pos plus minus]
  have inv : cov⁻¹ = (1/(1-r^2)) • !![1,-r;-r,1] := by
    apply Matrix.inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
      simp [cov,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [pos.ne'] <;> ring
  have form x y : Q x y = (x^2-2*r*x*y+y^2)/(1-r^2) := by
    dsimp only [Q]; rw [inv]; simp [dotProduct,mulVec,Fin.sum_univ_two]; ring
  have one (v : ℝ) (hv : 0<v) (w : ℝ) :
      v*(sqrt (2*w^2/v))^3 = (2*sqrt 2/sqrt v)*|w|^3 := by
    rw [sqrt_div (by positivity),sqrt_mul (by norm_num : (0:ℝ)≤2),sqrt_sq_eq_abs]
    have a := sq_sqrt hv.le; have b := sq_sqrt (by norm_num : (0:ℝ)≤2)
    rw [div_pow,mul_pow]; field_simp; ring_nf; rw [b,a]; ring
  have value w : M w = C*|w|^3 := by
    have same : Q w w=2*w^2/(1+r) := by rw [form]; field_simp [pos.ne',plus.ne']; ring
    have opp : Q w (-w)=2*w^2/(1-r) := by rw [form]; field_simp [pos.ne',minus.ne']; ring
    have rev : Q (-w) w = Q w (-w) := by rw [form,form]; ring
    have neg : Q (-w) (-w) = Q w w := by rw [form,form]; ring
    simp [M,s,rev,neg,same,opp,C]
    linear_combination (one _ plus w)/2 + (one _ minus w)/2
  refine ⟨inv,value,?_⟩; intro I _ w ε bound norm
  simp_rw [value]; rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (by dsimp only [C]; positivity)
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right (bound i) (sq_nonneg (w i))
  simp only [← mul_sum,norm,mul_one] at h; simpa only [pow_succ _ 2,sq_abs,mul_comm] using h

end MathlibExt.Complexity
