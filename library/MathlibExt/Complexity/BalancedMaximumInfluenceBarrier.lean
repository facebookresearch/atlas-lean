/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The first Walsh level forces a large individual influence on any balanced sign table.**
For $n>0$ let $M$ be the largest coordinate influence and $I$ their sum. Balance implies
$M\ge 1/n$ and $I\ge2-nM^2$. In particular $M^2+M\ge2/n$ and $M\ge2/n-4/n^2$.
No monotonicity assumption is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.29, p. 63, asks for the elementary maximum-influence bounds
for unbiased sign tables. All three bounds requested there are proved here, together with the
quadratic constraint M²+M≥2/n for an upper bound M on the individual influences. -/
theorem balanced_maximum_influence_barrier {n : ℕ} (hn : 0 < n) (f : BoolCube n → ℝ)
    (sign : ∀ x, f x = 1 ∨ f x = -1) (balance : (𝔼 x, f x) = 0) :
    ∃ j : Fin n, let M := boolInfluence f j
                 (∀ i, boolInfluence f i ≤ M) ∧ 1/(n:ℝ) ≤ M ∧
                   2-(n:ℝ)*M^2 ≤ boolTotalInfluence f ∧ 2/(n:ℝ) ≤ M^2+M ∧
                   2/(n:ℝ)-4/(n:ℝ)^2 ≤ M := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,_,maxj⟩ := exists_max_image univ (boolInfluence f) univ_nonempty
  let M := boolInfluence f j; let c := boolFourierCoeff n f
  have bound i : boolInfluence f i ≤ M := maxj i (mem_univ i)
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : boolTotalInfluence f ≤ n*M := by
    calc _ ≤ ∑ _ : Fin n,M := sum_le_sum fun i _ => bound i
         _ = _ := by simp
  have sqf x : f x^2=1 := by rcases sign x with h|h <;> norm_num [h]
  have mass : (∑ S,c S^2)=1 := by
    rw [←expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [sqf,Fintype.expect_const]
  have ce : c ∅=0 := (expect_eq_boolFourierCoeff_empty f).symm.trans balance
  have var : boolVariance f=1 := by
    rw [boolVariance_eq_expect_sq_sub_sq,balance]; simp_rw [sqf]; simp
  have mpos := boolVariance_le_boolTotalInfluence f; rw [var] at mpos
  have sing i : |c {i}| ≤ M := by
    have h := boolFourierCoeff_derivative f i {i}; simp only [mem_singleton_self,ite_true] at h
    dsimp only [c]; rw [←h,boolFourierCoeff_eq_expect]; apply le_trans _ (bound i)
    rw [expect_eq_sum_div_two_pow,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^n),
      boolInfluence_eq_expect_ite_ne sign,expect_eq_sum_div_two_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro x _
    rcases sign x with h|h <;> rcases sign (flipCoord x i) with e|e <;>
      norm_num [h,e,abs_mul,cubeChi_singleton]
  have term S : 2*c S^2 ≤ (S.card:ℝ)*c S^2+(∑ i : Fin n,if S={i} then c {i}^2 else 0) := by
    by_cases z : S=∅
    · simp [z, ce, eq_comm (a := (∅ : Finset (Fin n)))]
    by_cases h : S.card=1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h; simp; linarith
    · have two : 2 ≤ (S.card:ℝ) := by
        exact_mod_cast (show 2 ≤ S.card by
          have := card_pos.mpr (nonempty_iff_ne_empty.mpr z); omega)
      have pos : 0 ≤ ∑ i : Fin n,if S={i} then c {i}^2 else 0 :=
        sum_nonneg fun i _ => by split_ifs <;> positivity
      linarith only [mul_le_mul_of_nonneg_right two (sq_nonneg (c S)),pos]
  have compare := sum_le_sum (s := univ) (fun S _ => term S)
  rw [←mul_sum,mass,sum_add_distrib,←boolTotalInfluence_eq_sum_card_mul_sq,
    sum_comm (s := (univ : Finset (Finset (Fin n)))) (t := (univ : Finset (Fin n)))] at compare
  simp only [sum_ite_eq',mem_univ,ite_true,mul_one] at compare
  have upper : (∑ i : Fin n,c {i}^2) ≤ n*M^2 := by
    calc _ ≤ ∑ _ : Fin n,M^2 := sum_le_sum fun i _ => by
           simpa using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (sing i))).mpr (sing i)
         _ = _ := by simp
  have quad : 2/(n:ℝ) ≤ M^2+M := (div_le_iff₀ np).mpr (by linarith only [hi,compare,upper])
  refine ⟨j,bound,(div_le_iff₀ np).mpr (by linarith only [hi,mpos]),
    by linarith only [compare,upper],quad,?_⟩
  by_cases big : 2/(n:ℝ) ≤ M
  · linarith only [big,div_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg (n:ℝ))]
  · have nn := (abs_nonneg _).trans (sing j)
    have sqle := (sq_le_sq₀ nn (div_nonneg (by norm_num) np.le)).mpr (le_of_not_ge big)
    rw [div_pow] at sqle; norm_num at sqle; linarith only [sqle,quad]

end BooleanCube
