/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

private lemma byDegree {n : ℕ} (u : Finset (Fin n) → ℝ) :
    (∑ S,u S) = ∑ j ∈ range (n+1), ∑ S ∈ (univ : Finset (Fin n)).powersetCard j,u S := by
  simpa using sum_powerset (univ : Finset (Fin n)) u

/-- **Higher Fourier levels constrain the total singleton bias of a nonnegative score.**
At a correlation $0\le r\le1$, $r$ times the sum of absolute singleton coefficients is
at most the mean plus the sum of $r^j$ times uniform bounds for the homogeneous parts of
degrees $j\ge2$. For an indicator of density $d$, the singleton sum is at most
$\sqrt{3n}\,d^{3/4}$ and its first-level energy is at most $\sqrt{3n}\,d^{7/4}$.
These last bounds hold on the whole density range, including zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.57(a,c), p. 67, which asks for a positivity comparison and
rare-event singleton estimates with factor 2√2 and density at most 1/4. The comparison and the
improved factor √3 on the full density interval are proved here; the separate intermediate
estimate in (b) is not claimed. -/
theorem rare_event_singleton_sum {n : ℕ} (f : BoolCube n → ℝ) (non : ∀ x, 0 ≤ f x) :
    let c := boolFourierCoeff n f
    let d := 𝔼 x, f x
    let L := ∑ i, |c {i}|
    (∀ r ∈ Set.Icc (0:ℝ) 1, ∀ M : ℕ → ℝ,
      (∀ j ≥ 2, ∀ x, |∑ S ∈ (univ : Finset (Fin n)).powersetCard j, c S * cubeChi n S x| ≤ M j) →
      r*L ≤ d + ∑ j ∈ (range (n+1)).filter (fun j => 2 ≤ j), r^j*M j) ∧
      ((∀ x, f x = 0 ∨ f x = 1) → L ≤ sqrt (3*n:ℝ)*d^(3/4:ℝ) ∧
        (∑ i, c {i}^2) ≤ sqrt (3*n:ℝ)*d^(7/4:ℝ)) := by
  intro c d L; let x : BoolCube n := fun i => decide (c {i} ≤ 0)
  let H j := ∑ S ∈ (univ : Finset (Fin n)).powersetCard j, c S*cubeChi n S x
  have first : H 1 = -L := by
    dsimp only [H,L]; rw [powersetCard_one,sum_map, ← sum_neg_distrib]; apply sum_congr rfl
    intro i _; simp only [Function.Embedding.coeFn_mk,cubeChi_singleton]; dsimp only [x]
    by_cases h : c {i} ≤ 0
    · simp [h,abs_of_nonpos h]
    · simp [h,abs_of_pos (lt_of_not_ge h)]
  have zeroth : H 0 = d := by simp [H,c,d,← expect_eq_boolFourierCoeff_empty]
  constructor
  · intro r hr M hM
    have good := boolNoiseOp_nonneg (by rw [abs_of_nonneg hr.1]; exact hr.2) non x
    rw [boolNoiseOp_eq_sum,byDegree] at good
    have layer j : (∑ S ∈ (univ : Finset (Fin n)).powersetCard j,
        r^S.card*boolFourierCoeff n f S*cubeChi n S x) = r^j*H j := by
      rw [mul_sum]; exact sum_congr rfl fun S hs => by rw [(mem_powersetCard.mp hs).2]; ring
    simp_rw [layer] at good
    by_cases hn : n=0
    · subst n; simp [L,d,filter_singleton,non]
    have h1 : 1 ∈ range (n+1) := mem_range.mpr (by omega)
    have split : (∑ j ∈ range (n+1),r^j*H j) = d-r*L+
        ∑ j ∈ (range (n+1)).filter (fun j => 2≤j),r^j*H j := by
      rw [← sum_filter_add_sum_filter_not (range (n+1)) (fun j => 2≤j)]
      rw [show (range (n+1)).filter (fun j => ¬2≤j)={0,1} by ext j; simp; omega]
      simp [first,zeroth]; ring
    have ub := sum_le_sum (s := (range (n+1)).filter (fun j => 2≤j)) fun j hj =>
      mul_le_mul_of_nonneg_left ((le_abs_self (H j)).trans (hM j (mem_filter.mp hj).2 x))
        (pow_nonneg hr.1 j)
    linarith only [good,split,ub]
  · intro hf; let W := ∑ i,c {i}^2; have dp : 0≤d := expect_nonneg fun x _ => non x
    have hc := boolNoiseStab_le_rpow_of_indicator (ρ := 1/3) (by norm_num) (by norm_num) hf
    rw [boolNoiseStab_eq_sum] at hc
    have sub := sum_le_sum_of_subset_of_nonneg
      (subset_univ ((univ : Finset (Fin n)).powersetCard 1))
      (f := fun S => (1/3:ℝ)^S.card*c S^2) (by intros; positivity)
    rw [powersetCard_one,sum_map] at sub
    simp only [Function.Embedding.coeFn_mk,card_singleton,pow_one,← mul_sum] at sub
    have wle : W ≤ 3*d^(3/2:ℝ) := by norm_num at hc; dsimp only [W]; linarith only [sub,hc]
    have cs := sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin n => (1:ℝ)) (fun i => |c {i}|)
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      sq_abs] at cs
    have le : L≤sqrt (3*n:ℝ)*d^(3/4:ℝ) := by
      apply cs.trans; apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt wle) (sqrt_nonneg _)).trans_eq
      rw [sqrt_mul (by norm_num : (0:ℝ)≤3),sqrt_mul (by norm_num : (0:ℝ)≤3),
        sqrt_eq_rpow (d^_), ← rpow_mul dp]; norm_num; ring
    have each i : |c {i}| ≤ d := by
      dsimp only [c,d]; rw [boolFourierCoeff_eq_expect]; apply (abs_expect_le ..).trans_eq
      apply expect_congr rfl; intro y _; rw [abs_mul,abs_of_nonneg (non y),cubeChi_singleton]
      cases z : y i <;> simp
    refine ⟨le,?_⟩; have w : W≤d*L := by
      dsimp only [W,L]; rw [mul_sum]; apply sum_le_sum; intro i _; rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (each i) (abs_nonneg _)
    apply w.trans ((mul_le_mul_of_nonneg_left le dp).trans_eq _)
    rw [show (7/4:ℝ)=3/4+1 by norm_num,rpow_add' dp (by norm_num : (3/4:ℝ)+1≠0),rpow_one]; ring

end BooleanCube
