/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real
private lemma mgf {n : ℕ} (w : Fin n → ℝ) :
    (𝔼 x : BoolCube n, exp (∑ i, w i*cubeVal (x i))) ≤ exp ((∑ i,w i^2)/2) := by
  let F i (b : Bool) := exp (w i*cubeVal b)
  have fac : (𝔼 x : BoolCube n, ∏ i,F i (x i)) = ∏ i,𝔼 b,F i b := by
    simp only [Fintype.expect_eq_sum_div_card,BoolCube,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow,prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]
  have one i : (𝔼 b,F i b) ≤ exp (w i^2/2) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    simpa [F,cosh_eq] using cosh_le_exp_half_sq (w i)
  have le (S : Finset (Fin n)) : (∏ i ∈ S,𝔼 b,F i b) ≤ ∏ i ∈ S,exp (w i^2/2) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S out ih =>
      simp only [prod_insert out]; exact mul_le_mul (one i) ih
        (prod_nonneg fun j _ => expect_nonneg fun b _ => (exp_pos _).le) (exp_pos _).le
  simp_rw [exp_sum]; rw [fac,Finset.sum_div,exp_sum]; exact le univ

/-- **Tail contribution of a normalized linear threshold score.**
Give $n$ signs independent fair values and form the linear score $L=\sum_i a_i x_i$ with
real weights satisfying $\sum_i a_i^2=1$. For every real $s\ge1$, the contribution to its
absolute first moment from scores strictly beyond the threshold, in either direction, is
at most $(2s+2)\exp(-s^2/2)$. The expression measures score magnitude, not only how often
the threshold is exceeded.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Lemma 5.31, p. 128. -/
theorem threshold_score_tail {n : ℕ} (a : Fin n → ℝ) (norm : ∑ i, a i ^ 2 = 1)
    (s : ℝ) (hs : 1 ≤ s) :
    let L := fun x : BoolCube n => ∑ i,a i*cubeVal (x i)
    (𝔼 x, if s < |L x| then |L x| else 0) ≤ (2*s+2)*exp (-(s^2)/2) := by
  intro L
  have bound (t : ℝ) : (𝔼 x,exp (t*L x)) ≤ exp (t^2/2) := by
    have h := mgf (fun i => t*a i); simp only [mul_pow, ← mul_sum,norm,mul_one] at h
    simpa only [L,mul_sum,mul_assoc] using h
  have major (u : ℝ) (gt : s ≤ u) : u ≤ s*exp (s*(u-s)) := by
    have low := add_one_le_exp (s*(u-s))
    have pos : 0≤u-s := sub_nonneg.mpr gt
    nlinarith only [mul_le_mul_of_nonneg_left low (show 0 ≤ s by linarith),
      mul_nonneg pos (show 0 ≤ s^2-1 by nlinarith [hs])]
  let c := s*exp (-(s^2))
  have cp : 0 ≤ c := mul_nonneg (by linarith) (exp_pos _).le
  have tail u : (if s < |u| then |u| else 0) ≤ c*(exp (s*u)+exp ((-s)*u)) := by
    have same z : s*exp (s*(z-s)) = c*exp (s*z) := by
      dsimp only [c]; rw [mul_assoc, ← exp_add]; congr 2; ring
    split_ifs with high
    · by_cases h : 0≤u
      · rw [abs_of_nonneg h] at high ⊢; exact (major _ high.le).trans ((same _).le.trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) cp))
      · rw [abs_of_neg (lt_of_not_ge h)] at high ⊢
        have v := (major _ high.le).trans_eq (same _); rw [mul_neg, ← neg_mul] at v
        exact v.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) cp)
    · positivity
  have h := expect_le_expect (s := univ) fun x _ => tail (L x)
  rw [← mul_expect,expect_add_distrib] at h; apply h.trans
  have b := add_le_add (bound s) (bound (-s)); rw [neg_sq] at b
  calc _ ≤ c*(exp (s^2/2)+exp (s^2/2)) := mul_le_mul_of_nonneg_left b cp
       _ = 2*s*exp (-(s^2)/2) := by
         have ex : exp (-(s^2)) * exp (s^2/2) = exp (-(s^2)/2) := by
           rw [← exp_add]; congr 1; ring
         dsimp only [c]; rw [← ex]; ring
       _ ≤ _ := by gcongr; linarith

end BooleanCube
