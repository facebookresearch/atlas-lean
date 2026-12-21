/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.LevelInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real

private lemma profile {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x^2*log (1/x) ≤ y^2*log (1/y) := by
  have yp := hx.trans_le hxy
  have l : 1/2≤log (1/y) := by
    have ll := log_le_log (by norm_num : (0:ℝ)<2) (show 2≤1/y by apply (le_div_iff₀ yp).2; linarith)
    linarith [log_two_gt_d9]
  have H := log_le_sub_one_of_pos (div_pos yp hx)
  have eq : 1/x=(1/y)*(y/x) := by field_simp
  rw [eq,log_mul (by positivity) (by positivity)]
  have M : x*log (y/x) ≤ y-x := by
    have := mul_le_mul_of_nonneg_left H hx.le
    rwa [mul_sub,mul_one,show x*(y/x)=y by field_simp] at this
  have P : x≤(y+x)*log (1/y) := by
    nlinarith [mul_nonneg (show 0≤y+x by linarith) (sub_nonneg.mpr l)]
  nlinarith only [mul_le_mul_of_nonneg_left M hx.le,
    mul_le_mul_of_nonneg_left P (sub_nonneg.mpr hxy)]

private lemma indicator {n : ℕ} (h : BoolCube n → ℝ) (bit : ∀ x, h x = 0 ∨ h x = 1)
    (small : (𝔼 x, h x) ≤ 1 / 2) :
    (∑ S with S.card=1,boolFourierCoeff n h S^2) ≤ 2*exp 1*(𝔼 x,h x)^2*log (1/(𝔼 x,h x)) := by
  let a := 𝔼 x,h x
  have non x : 0≤h x := by rcases bit x with v|v <;> simp [v]
  by_cases z : a=0
  · have hz x := (expect_eq_zero_iff_of_nonneg (s := univ) (fun x _ => non x)).mp z x (mem_univ _)
    have r : h=fun _ => 0 := funext hz; simp [r]
  have ap := lt_of_le_of_ne (expect_nonneg (s := univ) fun x _ => non x) (Ne.symm z)
  have loglo : 1≤2*log (1/a) := by
    have ll := log_le_log (by norm_num : (0:ℝ)<2) (show 2≤1/a by apply (le_div_iff₀ ap).2; linarith)
    linarith [log_two_gt_d9]
  have H := level_k_inequality bit (k := 1) le_rfl (by simpa using loglo)
  have sub : (univ.filter fun S : Finset (Fin n) => S.card=1) ⊆ univ.filter fun S => S.card≤1 :=
    fun S mem => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2.le⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun S _ _ => sq_nonneg (boolFourierCoeff n h S))).trans
    (H.trans_eq (by push_cast; ring))

/-- **The first Fourier level of a strongly biased Boolean rule.**
Let $f$ take values $-1,+1$ on $n$ independent fair bits. Suppose the absolute value of
its mean is at least $1-\delta$, where $0\le\delta\le1$. The sum of the squared singleton
Fourier coefficients is at most $4\delta^2\log_2(2/\delta)$, with the bound interpreted
as zero at $\delta=0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Corollary 5.32, p. 129. The corollary gives the logarithmic bound for a
biased sign function; the base-two formulation and the zero-bias-parameter endpoint are made
explicit here. -/
theorem biased_rule_level_one {n : ℕ} (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (δ : Set.Icc (0 : ℝ) 1) (bias : 1 - (δ : ℝ) ≤ |𝔼 x, f x|) :
    (∑ S with S.card=1,boolFourierCoeff n f S^2) ≤ 4*(δ:ℝ)^2*logb 2 (2/δ) := by
  classical
  let m := 𝔼 x,f x; let s : ℝ := if 0≤m then 1 else -1
  have ss : s=1 ∨ s= -1 := by dsimp [s]; split <;> simp
  have sm : s*m=|m| := by
    dsimp only [s]; split_ifs with z
    · simp [abs_of_nonneg z]
    · simp [abs_of_neg (lt_of_not_ge z)]
  let h x := (1-s*f x)/2
  have bit x : h x=0 ∨ h x=1 := by rcases ss with b|b <;> rcases sg x with u|u <;> norm_num [h,b,u]
  let a := 𝔼 x,h x
  have mean : a=(1-|m|)/2 := by
    dsimp only [a,h]
    rw [← expect_div,expect_sub_distrib,Fintype.expect_const, ← mul_expect, ← sm]
  have non : 0≤a := expect_nonneg fun x _ => by rcases bit x with u|u <;> simp [u]
  have ha : a≤(δ:ℝ)/2 := by rw [mean]; change 1-(δ:ℝ)≤|m| at bias; linarith
  have hsmall : a≤1/2 := by linarith [δ.property.2]
  have co (S : Finset (Fin n)) (mem : S.card=1) :
      boolFourierCoeff n f S^2=4*boolFourierCoeff n h S^2 := by
    have eq : h=fun x => (1:ℝ)/2+(-s/2)*f x := by funext x; dsimp [h]; ring
    have ne : S≠∅ := by rintro rfl; simp at mem
    rw [eq,boolFourierCoeff_add,boolFourierCoeff_const,boolFourierCoeff_const_mul,
      ite_eq_right ne,zero_add]
    rcases ss with b|b <;> rw [b] <;> ring
  have sum : (∑ S with S.card=1,boolFourierCoeff n f S^2) =
      4*(∑ S with S.card=1,boolFourierCoeff n h S^2) := by
    rw [mul_sum]; exact sum_congr rfl fun S mem => co S (mem_filter.mp mem).2
  rw [sum]; have H := indicator h bit hsmall; change _ ≤ 2*exp 1*a^2*log (1/a) at H
  have d0 := δ.property.1; have d1 := δ.property.2
  have lognn : 0 ≤ logb 2 (2/(δ:ℝ)) := by
    by_cases z : (δ:ℝ)=0
    · simp [z]
    · apply logb_nonneg (by norm_num)
      exact (le_div_iff₀ (lt_of_le_of_ne d0 (Ne.symm z))).mpr (by linarith)
  by_cases z : a=0
  · have Hz : 2*exp 1*a^2*log (1/a)=0 := by rw [z]; norm_num
    rw [Hz] at H
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) H).trans (by positivity)
  have A := profile (lt_of_le_of_ne non (Ne.symm z)) ha (show (δ:ℝ)/2≤1/2 by linarith)
  rw [show 1/((δ:ℝ)/2)=2/δ by ring] at A
  have L : log (2/(δ:ℝ))=logb 2 (2/δ)*log 2 := by
    rw [logb]; field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne']
  have c : 2*exp 1*log 2≤4 := by
    have D := mul_le_mul exp_one_lt_d9.le log_two_lt_d9.le
      (log_pos (by norm_num : (1:ℝ)<2)).le (by norm_num)
    linarith
  have Q := mul_le_mul_of_nonneg_left A (show 0≤2*exp 1 by positivity)
  rw [L] at Q
  nlinarith only [Q,H,mul_le_mul_of_nonneg_right c (mul_nonneg (sq_nonneg (δ:ℝ)) lognn)]

end BooleanCube
