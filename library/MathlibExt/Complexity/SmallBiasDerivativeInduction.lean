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
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma avgAbs {A : Type*} [Fintype A] [Nonempty A] (u v : A → ℝ) {e : ℝ}
    (h : ∀ a, |u a - v a| ≤ e) : |(𝔼 a,u a)-(𝔼 a,v a)| ≤ e := by
  rw [← expect_sub_distrib]; exact (abs_expect_le ..).trans
    ((expect_le_expect fun a _ => h a).trans_eq (Fintype.expect_const _))
private lemma energy_shift {n} {R : Type*} [Fintype R] [Nonempty R] (G : R → BoolCube n)
    (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) {ε : ℝ}
    (bias : ∀ S : Finset (Fin n), S.Nonempty → |𝔼 r,cubeChi n S (G r)| ≤ ε) :
    (𝔼 x,(𝔼 r,f (cubeMul x (G r)))^2) ≤ (𝔼 x,f x)^2+ε^2 := by
  classical
  let a := boolFourierCoeff n f; let b S := 𝔼 r,cubeChi n S (G r)
  let g x := 𝔼 r,f (cubeMul x (G r))
  have repr x : g x = ∑ S,(a S*b S)*cubeChi n S x := by
    dsimp only [g]
    conv_lhs => enter [2,r]; rw [← sum_boolFourierCoeff_mul_cubeChi f (cubeMul x (G r))]
    rw [expect_sum_comm]; apply sum_congr rfl; intro S _
    simp only [cubeChi_cubeMul, ← mul_expect,a,b]; ring
  have norm : ∑ S,a S^2=1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; have one x : f x^2=1 := by
      rcases sg x with h|h <;> simp [h]
    simp [one]
  have co S : boolFourierCoeff n g S=a S*b S := by rw [funext repr,boolFourierCoeff_sum_mul_cubeChi]
  have le : (∑ S ∈ univ.erase ∅,(a S*b S)^2) ≤ ε^2 := by
    calc _ ≤ ∑ S ∈ univ.erase ∅,a S^2*ε^2 := sum_le_sum fun S hs => by
           rw [mul_pow]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
           have B := bias S (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hs))
           simpa only [b,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) B 2
         _ ≤ ∑ S,a S^2*ε^2 := sum_le_univ_sum_of_nonneg fun _ => by positivity
         _ = _ := by rw [← sum_mul,norm,one_mul]
  change (𝔼 x,g x^2) ≤ _; rw [expect_sq_eq_sum_boolFourierCoeff_sq,
    ← sum_erase_add _ _ (mem_univ ∅),expect_eq_boolFourierCoeff_empty]; simp_rw [co]
  have em : b ∅=1 := by simp [b]
  rw [em,mul_one]; dsimp only [a] at le ⊢; linarith

/-- **The inductive error estimate for sums of small-bias samples.**
Let $f$ be a sign table on $n$ bits. Suppose a first finite nonempty uniform seed produces
a word $Z$ whose expectation on each test $x\mapsto f(xu)f(xv)$ differs from uniform by
at most $\eta\ge0$, for every pair of shifts $u,v$. Products of words multiply their signs
coordinatewise. A second, independent finite nonempty uniform seed produces $Y$ with all
nonempty parity biases at most $\varepsilon\ge0$. If $\varepsilon^2\le\eta$, then the mean
of $f(ZY)$ differs from its uniform mean by at most $3\sqrt\eta$. This is the induction
step that passes from fooling translated derivatives to fooling the next degree.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, The proof of Viola’s theorem, pp. 161–163, passes from fooled translated
differences to the next binary degree using convolution powers of a small-bias density. The
one-step inequality under the separately supplied translated-product and parity error
hypotheses is proved here. -/
theorem small_bias_derivative_induction {n} {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (Z : A → BoolCube n) (Y : B → BoolCube n) (f : BoolCube n → ℝ)
    (sg : ∀ x, f x = 1 ∨ f x = -1) (ε η : ℝ) (nonneg : 0 ≤ ε) (order : ε ^ 2 ≤ η)
    (bias : ∀ S : Finset (Fin n), S.Nonempty → |𝔼 b,cubeChi n S (Y b)| ≤ ε)
    (good : ∀ u v, |(𝔼 a,f (cubeMul (Z a) u)*f (cubeMul (Z a) v))-
      (𝔼 x,f (cubeMul x u)*f (cubeMul x v))| ≤ η) :
    |(𝔼 a,𝔼 b,f (cubeMul (Z a) (Y b)))-(𝔼 x,f x)| ≤ 3*Real.sqrt η := by
  let μ := 𝔼 x,f x; let g x := 𝔼 b,f (cubeMul x (Y b)); let t := 𝔼 a,g (Z a)
  have shift x : (𝔼 u,f (cubeMul x u))=μ := by
    simpa only [cubeMul_comm x] using expect_comp_cubeMul f x
  have M v : |μ*((𝔼 a,f (cubeMul (Z a) v))-μ)| ≤ η := by
    have H := avgAbs _ _ fun u => good u v
    conv at H => lhs; arg 1; lhs; rw [expect_comm]
    conv at H => lhs; arg 1; rhs; rw [expect_comm]
    simp only [← expect_mul,shift, ← mul_expect,expect_comp_cubeMul] at H; simpa [μ,mul_sub] using H
  have large : |μ*(t-μ)| ≤ η := by
    have H := avgAbs _ _ fun b => (show |μ*(𝔼 a,f (cubeMul (Z a) (Y b)))-μ*μ| ≤ η by
      rw [← mul_sub]; exact M _)
    simp only [← mul_expect,Fintype.expect_const] at H
    dsimp only [t,g]; rw [expect_comm]; simpa [mul_sub] using H
  have sq x : g x^2 = 𝔼 b,𝔼 c,f (cubeMul x (Y b))*f (cubeMul x (Y c)) := by
    rw [sq,expect_mul_expect]
  have small : (𝔼 a,g (Z a)^2) ≤ μ^2+ε^2+η := by
    have H := avgAbs _ _ (fun b => avgAbs _ _ (fun c => good (Y b) (Y c)))
    have E := energy_shift Y f sg bias
    change (𝔼 x,g x^2) ≤ μ^2+ε^2 at E
    simp_rw [sq]; conv_lhs => rw [expect_comm]; enter [2,b]; rw [expect_comm]
    simp_rw [sq] at E; conv at E => lhs; rw [expect_comm]; enter [2,b]; rw [expect_comm]
    linarith [(abs_le.mp H).2]
  have eta0 := (pow_nonneg nonneg 2).trans order; have rt := Real.sq_sqrt eta0
  have rp := Real.sqrt_nonneg η
  change |t-μ| ≤ _
  by_cases h : Real.sqrt η < |μ|
  · rw [abs_mul] at large; by_contra! bad
    have pos : 0 < |t-μ| := by linarith
    nlinarith only [large,mul_lt_mul_of_pos_right h pos,
      mul_le_mul_of_nonneg_left bad.le rp,rt,eta0]
  · have mu := (sq_le_sq₀ (abs_nonneg μ) rp).mpr (le_of_not_gt h)
    have J := expect_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (fun a => g (Z a))
    have jj : t^2 ≤ 𝔼 a,g (Z a)^2 := by simpa [t] using J
    have ab : |t| ≤ 2*Real.sqrt η := by nlinarith [sq_abs t,sq_abs μ,abs_nonneg t]
    exact (abs_sub _ _).trans (by linarith [le_of_not_gt h])

end BooleanCube
