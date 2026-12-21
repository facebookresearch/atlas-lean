/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma avg_diff {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ) {e : ℝ}
    (h : ∀ i, |a i - b i| ≤ e) : |(𝔼 i, a i) - (𝔼 i, b i)| ≤ e := by
  rw [← expect_sub_distrib]; exact (abs_expect_le ..).trans
    ((expect_le_expect fun i _ => h i).trans_eq (Fintype.expect_const _))

/-- **Two small-bias samples fool quadratic phases.** A generator maps a uniform seed from a
finite nonempty set into the $n$-bit sign cube. Assume the mean of every product over a
nonempty set of coordinates has magnitude at most $0\le\varepsilon\le1$. Let $f$ be a sign
table whose translated products $f(xu)f(xv)$ are each a signed parity as functions of $x$;
this is the derivative condition for a binary quadratic phase. Multiplication of cube points
is coordinatewise. Taking the product of two independent generator outputs changes the mean
of $f$ from its uniform value by at most $3\sqrt{\varepsilon}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Viola’s theorem, p. 161, gives error at most $9\sqrt{\varepsilon}$ in its
degree-two specialization, and Proposition 6.50, p. 162, gives the binary degree drop for
translated differences. The bound $3\sqrt{\varepsilon}$ under the stated translated-product
hypothesis is proved here. -/
theorem two_draw_quadratic_fooling {n : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (gen : R → BoolCube n) (f : BoolCube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (quad : ∀ u v, ∃ (b : Bool) (S : Finset (Fin n)), ∀ x,
      f (cubeMul x u) * f (cubeMul x v) = cubeVal b * cubeChi n S x)
    {ε : ℝ} (he : 0 ≤ ε) (h1 : ε ≤ 1)
    (bias : ∀ S : Finset (Fin n), S.Nonempty → |𝔼 r, cubeChi n S (gen r)| ≤ ε) :
    |(𝔼 r, 𝔼 s, f (cubeMul (gen r) (gen s))) - (𝔼 x, f x)| ≤ 3*Real.sqrt ε := by
  classical
  let m := 𝔼 x, f x; let g x := 𝔼 r, f (cubeMul x (gen r))
  let a := 𝔼 r, g (gen r)
  let D (x u v : BoolCube n) := f (cubeMul x u)*f (cubeMul x v)
  have deriv (u v) : |(𝔼 r, D (gen r) u v) - (𝔼 x, D x u v)| ≤ ε := by
    obtain ⟨b,S,h⟩ := quad u v; simp only [D,h, ← mul_expect, ← mul_sub,abs_mul,abs_cubeVal,one_mul]
    by_cases e : S=∅
    · simpa [e] using he
    · have z : (𝔼 x, cubeChi n S x) = 0 := by
          rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite,ite_eq_right e]; simp
      simpa [z] using bias S (nonempty_iff_ne_empty.mpr e)
  have avg (x : BoolCube n) : (𝔼 u, f (cubeMul x u)) = m := by
    simpa only [cubeMul_comm x] using expect_comp_cubeMul f x
  have meanProd (v) : |m*(g v-m)| ≤ ε := by
    have h := avg_diff _ _ (fun u => deriv u v)
    conv at h => lhs; arg 1; lhs; rw [expect_comm]
    conv at h => lhs; arg 1; rhs; rw [expect_comm]
    simp only [D, ← expect_mul,avg, ← mul_expect] at h
    rw [expect_comp_cubeMul] at h; simpa only [g,mul_sub,cubeMul_comm v] using h
  have sqg : (𝔼 r, g (gen r)^2) ≤ (𝔼 x, g x^2) + ε := by
    have ex (x) : g x^2 = 𝔼 u : R, 𝔼 v : R, D x (gen u) (gen v) := by
      rw [sq,expect_mul_expect]
    simp_rw [ex]; conv_lhs => rw [expect_comm]; enter [2,u]; rw [expect_comm]
    conv_rhs => lhs; rw [expect_comm]; enter [2,u]; rw [expect_comm]
    have hh := avg_diff _ _ (fun u : R => avg_diff _ _ (fun v : R => deriv (gen u) (gen v)))
    linarith [le_abs_self ((𝔼 u, 𝔼 v, 𝔼 r, D (gen r) (gen u) (gen v)) -
      𝔼 u, 𝔼 v, 𝔼 x, D x (gen u) (gen v))]
  have energy : (𝔼 x, g x^2) ≤ m^2 + ε^2 := by
    let c := boolFourierCoeff n f
    have synth x : g x = ∑ S, (c S * 𝔼 r, cubeChi n S (gen r)) * cubeChi n S x := by
      dsimp only [g]
      conv_lhs => enter [2,r]; rw [← sum_boolFourierCoeff_mul_cubeChi f (cubeMul x (gen r))]
      rw [expect_sum_comm]; apply sum_congr rfl; intro S _
      simp only [cubeChi_cubeMul, ← mul_expect]; ring
    have coeff (S) : boolFourierCoeff n g S = c S * 𝔼 r, cubeChi n S (gen r) := by
      rw [funext synth]; exact boolFourierCoeff_sum_mul_cubeChi ..
    have sum1 : ∑ S, c S^2 = 1 := by
      rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; simp [show ∀ x, f x^2 = 1 by
        intro x; rcases sign x with h|h <;> simp [h]]
    rw [expect_sq_eq_sum_boolFourierCoeff_sq, ← sum_erase_add _ _ (mem_univ ∅)]
    have em : c ∅ = m := (expect_eq_boolFourierCoeff_empty f).symm
    simp only [coeff,cubeChi_empty,Fintype.expect_const,mul_one,em]
    have bound : (∑ S ∈ univ.erase ∅, (c S * 𝔼 r, cubeChi n S (gen r))^2) ≤ ε^2 := by
      calc _ ≤ ∑ S ∈ univ.erase ∅, c S^2 * ε^2 := sum_le_sum fun S hs => by
             rw [mul_pow]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
             nlinarith [sq_abs (𝔼 r, cubeChi n S (gen r)),sq_le_sq₀ (abs_nonneg _) he |>.mpr
               (bias S (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hs)))]
           _ ≤ ∑ S, c S^2 * ε^2 := sum_le_univ_sum_of_nonneg fun _ => by positivity
           _ = _ := by rw [← sum_mul,sum1,one_mul]
    linarith
  have meanClose : |m*(a-m)| ≤ ε := by
    have h := avg_diff _ _ (fun r =>
      (show |m*g (gen r)-m*m| ≤ ε by rw [← mul_sub]; exact meanProd _))
    simpa only [← mul_expect,Fintype.expect_const, ← mul_sub,a] using h
  change |a-m| ≤ _
  have root := Real.sq_sqrt he; have pos := Real.sqrt_nonneg ε
  by_cases large : Real.sqrt ε < |m|
  · rw [abs_mul] at meanClose; by_contra! h
    have := mul_lt_mul_of_pos_right large
      (lt_of_le_of_lt (by positivity : (0:ℝ) ≤ 3 * Real.sqrt ε) h)
    nlinarith [abs_nonneg (a-m),mul_le_mul_of_nonneg_left h.le pos]
  · have mm : m^2 ≤ ε := by
      nlinarith [sq_abs m,(sq_le_sq₀ (abs_nonneg m) pos).mpr (le_of_not_gt large)]
    have aa : a^2 ≤ 𝔼 r, g (gen r)^2 := by
      simpa [a] using expect_mul_sq_le_sq_mul_sq univ (fun _ : R => (1:ℝ)) (fun r => g (gen r))
    have ab : |a| ≤ 2*Real.sqrt ε := by
      nlinarith [sq_abs a,abs_nonneg a,mul_nonneg he (sub_nonneg.mpr h1)]
    exact (abs_sub _ _).trans (by linarith [le_of_not_gt large])

end BooleanCube
