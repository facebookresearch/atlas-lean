/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BonamiLemma
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open StatMech.Probability

/-- **Fourth moment of a predictor truncated to low-order parities.**
On the uniform $n$-bit cube, take any real response $f$ and any collection of parities
using at most $k$ bits each. Let $g$ retain exactly those terms in the Fourier expansion
of $f$. For $0<r\le1$, let $T_r f$ be the expected response after independently flipping
each bit with probability $(1-r)/2$. Then $r^{4k}\mathbb E[g^4]$ is at most
$9^k\mathbb E[(T_r f)^4]$. The original response need not have degree at most $k$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Lemma 10.38, p. 300. The book takes all parities up to the cutoff; the
extension to any chosen subcollection, in fourth-moment form, is proved here. -/
theorem noisy_projection_moment {n k : ℕ} (f : BoolCube n → ℝ) (U : Finset (Finset (Fin n)))
    (size : ∀ S ∈ U, S.card ≤ k) (r : ℝ) (hr : r ∈ Set.Ioc 0 1) :
    let g := fun x => ∑ S ∈ U, boolFourierCoeff n f S * cubeChi n S x
    r ^ (4*k) * (𝔼 x, g x ^ 4) ≤ 9 ^ k * (𝔼 x, boolNoiseOp r f x ^ 4) := by
  classical
  intro g
  let a S := if S∈U then boolFourierCoeff n f S else 0
  have repr : g=fun x => ∑ S,a S*cubeChi n S x := by
    funext x; simp [g,a,ite_mul]
  have coeff S : boolFourierCoeff n g S=a S := by rw [repr,boolFourierCoeff_sum_mul_cubeChi]
  have deg : MultilinearDegreeLE n g k := fun S h => by
    rw [coeff]; exact ite_eq_right fun hs => (size S hs).not_gt h
  have energy : r^(2*k)*(𝔼 x,g x^2) ≤ 𝔼 x,boolNoiseOp r f x^2 := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq,expect_sq_eq_sum_boolFourierCoeff_sq,mul_sum]
    apply sum_le_sum; intro S _; rw [coeff,boolFourierCoeff_boolNoiseOp,mul_pow]
    by_cases h : S∈U
    · simp only [a,ite_eq_left h]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← pow_mul]; apply pow_le_pow_of_le_one hr.1.le hr.2; nlinarith [size S h]
    · rw [show a S=0 from ite_eq_right h,show (0:ℝ)^2=0 by norm_num,mul_zero]
      positivity
  let u := boolNoiseOp r f
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun x => u x^2) (fun _ => (1:ℝ))
  simp only [← pow_mul,mul_one,one_pow,Fintype.expect_const] at cs
  have ps : 0≤r^(2*k)*(𝔼 x,g x^2) := mul_nonneg (pow_nonneg hr.1.le _)
    (expect_nonneg fun x _ => sq_nonneg _)
  have e := (pow_le_pow_left₀ ps energy 2).trans cs
  calc _ ≤ r^(4*k)*(9^k*(𝔼 x,g x^2)^2) := by
           apply mul_le_mul_of_nonneg_left (bonami_lemma g deg) (pow_nonneg hr.1.le _)
       _ = 9^k*(r^(2*k)*(𝔼 x,g x^2))^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)

end BooleanCube
