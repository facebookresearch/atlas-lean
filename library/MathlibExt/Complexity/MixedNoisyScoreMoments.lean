/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Real Finset StatMech.Probability
open scoped BigOperators

/-- **Mixed products of squared noisy scores at an even moment.**
Let $r$ be a positive integer and choose $r$ real tests on the uniform $n$-bit cube.
Apply the Boolean noise operator with correlation $1/\sqrt{2r-1}$ to each test, then
evaluate them all at the same word. The mean of the product of their squared results
is at most the product of their original second moments.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.35, p. 277, which asks for the mixed even-moment inequality
at correlation 1/√(2r−1). The source poses this as an exercise; the proof here combines the
Hypercontractivity Theorem with the weighted AM–GM inequality. -/
theorem mixed_noisy_score_moments {n r : ℕ} (hr : 0 < r) (f : Fin r → BoolCube n → ℝ) :
    let ρ := (sqrt (2*(r:ℝ)-1))⁻¹
    (𝔼 x, ∏ i, (boolNoiseOp ρ (f i) x)^2) ≤ ∏ i, (𝔼 x, (f i x)^2) := by
  classical
  intro ρ; let q : ℝ := 2*r; have rp : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have r1 : (1:ℝ)≤r := by exact_mod_cast hr
  have q2 : 2≤q := by dsimp [q]; linarith
  let z i := boolNoiseOp ρ (f i); let v i := 𝔼 x,(f i x)^2
  have vp i : 0≤v i := expect_nonneg fun _ _ => sq_nonneg _
  let m i := 𝔼 x, |z i x|^(2*r)
  have powBound i : m i≤(v i)^r := by
    have h := hypercontractivity_theorem (f i) (p := 2) (q := q) (ρ := ρ) (by norm_num) q2
      (inv_nonneg.mpr (sqrt_nonneg _)) (by dsimp only [ρ,q]; norm_num [one_div,sqrt_inv])
    have normEq (k : ℝ) (g : BoolCube n → ℝ) : bnt_qnorm k g=(𝔼 x,|g x|^k)^(1/k) := by
      rw [bnt_qnorm,bnt_qnormPow,bnt_uexp,Fintype.expect_eq_sum_div_card,card_boolCube]
      push_cast; rw [Fintype.card_fin]
    rw [normEq,normEq] at h; simp only [rpow_two,sq_abs] at h
    have H := rpow_le_rpow
      (rpow_nonneg (expect_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) _) h
      (by linarith : 0≤q)
    rw [one_div,rpow_inv_rpow (expect_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _)
      (by linarith : q≠0), ← rpow_mul (vp i)] at H
    have expEq : (1/2:ℝ)*q=(r:ℝ) := by dsimp [q]; ring
    rw [expEq,rpow_natCast] at H
    simpa only [m,q, show 2*(r:ℝ)=((2*r:ℕ):ℝ) by push_cast; rfl,rpow_natCast] using H
  by_cases null : ∃ i,v i=0
  · obtain ⟨i,h⟩ := null; have H := powBound i; rw [h,zero_pow hr.ne'] at H
    have all : ∀ x,z i x=0 := by
      intro x; have sumzero : (∑ x,|z i x|^(2*r))=0 := by
        change (𝔼 x,|z i x|^(2*r))≤0 at H; rw [Fintype.expect_eq_sum_div_card] at H
        have le := (div_le_iff₀ (by positivity)).mp H
        exact le_antisymm (by simpa using le) (sum_nonneg fun _ _ => by positivity)
      have val := (sum_eq_zero_iff_of_nonneg
        (fun x _ => show 0≤|z i x|^(2*r) by positivity)).mp sumzero x (mem_univ x)
      exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero val)
    have zero x : (∏ j,(z j x)^2)=0 := prod_eq_zero (mem_univ i) (by simp [all])
    simp_rw [show ∀ x,(∏ j,(boolNoiseOp ρ (f j) x)^2)=0 from zero]
    rw [Fintype.expect_const]; exact prod_nonneg fun j _ => vp j
  push Not at null
  let g i x := (z i x)^2/v i
  have localBound x : (∏ i,g i x)≤∑ i,(1/(r:ℝ))*(g i x)^r := by
    have h := geom_mean_le_arith_mean_weighted univ (fun _ : Fin r => 1/(r:ℝ)) (fun i => (g i x)^r)
      (fun _ _ => by positivity) (by simp [hr.ne']) (fun i _ => by dsimp [g]; positivity)
    have inv i : ((g i x)^r)^(1/(r:ℝ))=g i x := by
      rw [← rpow_natCast_mul (div_nonneg (sq_nonneg _) (vp _)),one_div,
        mul_inv_cancel₀ rp.ne',rpow_one]
    simpa only [inv] using h
  have avg i : (𝔼 x,(g i x)^r)≤1 := by
    simp only [g,div_pow, ← expect_div, ← pow_mul]
    apply (div_le_one (pow_pos (lt_of_le_of_ne (vp i) (Ne.symm (null i))) _)).mpr
    simpa only [m,pow_mul,abs_pow,sq_abs] using powBound i
  have H := expect_le_expect (s := univ) fun x _ => localBound x
  rw [expect_sum_comm] at H; simp_rw [← mul_expect] at H
  have K := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (avg i) (by positivity : 0≤1/(r:ℝ))
  have final := H.trans K
  simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one_div_cancel rp.ne'] at final
  simp only [g,prod_div_distrib, ← expect_div] at final
  exact (div_le_one (prod_pos fun i _ => lt_of_le_of_ne (vp i) (Ne.symm (null i)))).mp final

end BooleanCube
