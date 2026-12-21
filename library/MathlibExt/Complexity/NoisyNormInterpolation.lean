/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import MathlibExt.Probability.Hypercontractivity.BooleanCube
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real StatMech.Probability

private lemma powers (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (k : ℕ) : (x^a)^k=(x^k)^a := by
  rw [← rpow_natCast (x^a) k, ← rpow_mul hx, ← rpow_natCast x k, ← rpow_mul hx,mul_comm]

private lemma mix {ι : Type*} [Fintype ι] (X Y : ι → ℝ) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1) :
    (∑ i,(X i)^a*(Y i)^b)≤(∑ i,X i)^a*(∑ i,Y i)^b := by
  rcases ha.eq_or_lt with e|a0
  · have A : a=0 := e.symm; have B : b=1 := by linarith
    simp [A,B]
  rcases hb.eq_or_lt with e|b0
  · have B : b=0 := e.symm; have A : a=1 := by linarith
    simp [A,B]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) (holderConjugate_one_div a0 b0 sum)
    (fun i _ => rpow_nonneg (hx i) a) (fun i _ => rpow_nonneg (hy i) b)
  simpa only [← rpow_mul (hx _), ← rpow_mul (hy _),mul_one_div_cancel a0.ne',
    mul_one_div_cancel b0.ne',rpow_one,one_div_one_div] using h

/-- **A noisy cube score interpolates between its two second norms.**
Let $q\ge2$ be finite and $r,\lambda\in[0,1]$ with $r^\lambda\le1/\sqrt{q-1}$. For a real
score $f$ on uniform bits, the $q$-norm of $T_r f$ is at most
$\lVert T_r f\rVert_2^{1-\lambda}\lVert f\rVert_2^\lambda$. The noise operator independently
correlates each bit with its original value by $r$. Zeroth powers are one, including at zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.22, p. 273, which asks for the two-factor strengthening of
(2,q) hypercontractivity. The finite-real-q cube inequality, with endpoint weights interpreted
by real powers, is proved here. -/
theorem noisy_norm_interpolation {n : ℕ} (f : BoolCube n → ℝ) {q : ℝ} (hq : 2 ≤ q)
    (r l : Set.Icc (0 : ℝ) 1) (h : (r : ℝ) ^ (l : ℝ) ≤ 1 / sqrt (q - 1)) :
    bnt_qnorm q (boolNoiseOp r f) ≤ (bnt_qnorm 2 (boolNoiseOp r f)) ^ (1 - (l : ℝ)) *
      (bnt_qnorm 2 f) ^ (l : ℝ) := by
  let a := 1-(l:ℝ); let u := (r:ℝ)^a; let v := (r:ℝ)^(l:ℝ)
  have a0 : 0≤a := sub_nonneg.mpr l.property.2
  have uv : v*u=r := by
    dsimp only [u,v]; rw [← rpow_add' r.property.1 (by dsimp [a]; linarith : (l:ℝ)+a≠0),
      show (l:ℝ)+a=1 by dsimp [a]; ring,rpow_one]
  have hc := hypercontractivity_theorem (boolNoiseOp u f) (by norm_num : (1:ℝ)≤2) hq
    (rpow_nonneg r.property.1 (l:ℝ))
    (by norm_num [sqrt_div,v] at h ⊢; exact h : v≤sqrt ((2-1)/(q-1)))
  rw [boolNoiseOp_boolNoiseOp,uv] at hc
  apply hc.trans; apply (sq_le_sq₀ (bnt_qnorm_nonneg ..) (mul_nonneg
    (rpow_nonneg (bnt_qnorm_nonneg ..) _) (rpow_nonneg (bnt_qnorm_nonneg ..) _))).mp
  have spec (z : ℝ) : bnt_qnorm 2 (boolNoiseOp z f)^2=∑ S,(z^S.card*boolFourierCoeff n f S)^2 := by
    rw [bnt_qnorm_two_sq,expect_sq_eq_sum_boolFourierCoeff_sq]
    simp_rw [boolFourierCoeff_boolNoiseOp]
  rw [mul_pow,powers _ (bnt_qnorm_nonneg ..),powers _ (bnt_qnorm_nonneg ..),spec,spec,
    bnt_qnorm_two_sq,expect_sq_eq_sum_boolFourierCoeff_sq]
  let c := boolFourierCoeff n f
  have id (S : Finset (Fin n)) : (u^S.card*c S)^2=(((r:ℝ)^S.card*c S)^2)^a*(c S^2)^(l:ℝ) := by
    dsimp only [u]; rw [mul_pow,mul_pow,powers _ r.property.1,powers _ (pow_nonneg r.property.1 _)]
    rw [mul_rpow (sq_nonneg _) (sq_nonneg _),mul_assoc,
      ← rpow_add' (sq_nonneg _) (by dsimp [a]; linarith : a+(l:ℝ)≠0),
      show a+(l:ℝ)=1 by dsimp [a]; ring,rpow_one]
  change (∑ S,(u^S.card*c S)^2)≤_; simp_rw [id]
  exact mix _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) a0 l.property.1 (by dsimp [a]; ring)

end BooleanCube
