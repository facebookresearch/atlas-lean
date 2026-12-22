/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeFriedgut
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real

/-- **Noise stability forces an influential voter in an unbiased sign rule.**
For a sign rule of mean zero on a nonempty set of independent fair bits, let $I$ be its
total influence and $M$ its largest coordinate influence. At noise correlation $1/3$,
three times its stability lies between $3\cdot3^{-I}$ and its total stable influence.
The latter sums the coordinate energies, weighting a size-$k$ term at a participating
coordinate by $(1/3)^{k-1}$. It is bounded by the sum of the $3/2$ powers of the
coordinate influences, which in turn is at most $\sqrt M\,I$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, proof of the KKL Edge-Isoperimetric Theorem, displayed chain, pp.
267–268, and equation (9.15), p. 268. -/
theorem kkl_stability_chain {n : ℕ} [NeZero n] (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (mean : (𝔼 x, f x) = 0) :
    let I := boolTotalInfluence f
    let M := univ.sup' univ_nonempty (boolInfluence f)
    let S := boolNoiseStab (1/3) f
    let J := ∑ i : Fin n, ∑ T with i ∈ T, (1/3 : ℝ)^(T.card-1)*boolFourierCoeff n f T^2
    let K := ∑ i : Fin n, boolInfluence f i * sqrt (boolInfluence f i)
    3*(3:ℝ)^(-I) ≤ 3*S ∧ 3*S ≤ J ∧ J ≤ K ∧ K ≤ sqrt M*I := by
  classical
  intro I M S J K; let w T := boolFourierCoeff n f T^2
  have mass : ∑ T,w T=1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have H x : f x^2=1 := by rcases sg x with h|h <;> simp [h]
    simp [H]
  have zero : w ∅=0 := by simp [w, ← expect_eq_boolFourierCoeff_empty,mean]
  have Ieq : I=∑ T,(T.card:ℝ)*w T := boolTotalInfluence_eq_sum_card_mul_sq f
  have Seq : S=∑ T,(1/3:ℝ)^T.card*w T := boolNoiseStab_eq_sum _ _
  have jensen := (convexOn_rpow_left (show (0:ℝ)<1/3 by norm_num)).map_sum_le
    (t := univ) (w := w) (fun T _ => sq_nonneg _) mass (fun T _ => Set.mem_univ (T.card:ℝ))
  refine ⟨?_,?_,sum_le_sum fun i _ => stableInfluence_third_le sg i,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Seq,Ieq,rpow_neg_eq_inv_rpow, ← one_div]
    simpa only [smul_eq_mul,rpow_natCast,mul_comm] using jensen
  · dsimp only [J]; simp_rw [sum_filter]; rw [sum_comm,Seq,mul_sum]; apply sum_le_sum; intro T _
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rcases T.eq_empty_or_nonempty with z|ne
    · simp [z,zero]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne.card_pos.ne')
      change 3*((1/3:ℝ)^T.card*w T)≤(T.card:ℝ)*((1/3:ℝ)^(T.card-1)*w T)
      rw [hk,pow_succ,Nat.succ_sub_one,Nat.cast_succ]
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k)
        (mul_nonneg (show 0≤(1/3:ℝ)^k by positivity) (sq_nonneg (boolFourierCoeff n f T)))]
  · dsimp only [K,I,boolTotalInfluence]; rw [mul_sum]; apply sum_le_sum; intro i _; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (le_sup' (boolInfluence f) (mem_univ i)))
      (boolInfluence_nonneg _ _)

end BooleanCube
