/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def flipMask {n : ℕ} (r : Fin n → Fin 3) (j : Fin 3) : BoolCube n :=
  fun i => decide (r i ≠ j)
private lemma pair_mean {n : ℕ} (f : BoolCube n → ℝ) (a b : Fin 3) (h : a ≠ b) :
    (𝔼 r : Fin n → Fin 3, 𝔼 x, f (cubeMul x (flipMask r a))*f (cubeMul x (flipMask r b))) =
      ∑ S, (-1/3:ℝ)^S.card * boolFourierCoeff n f S^2 := by
  let m (r : Fin n → Fin 3) := cubeMul (flipMask r a) (flipMask r b)
  have conv (r) : (𝔼 x, f (cubeMul x (flipMask r a))*f (cubeMul x (flipMask r b))) =
      boolConv f f (m r) := by
    rw [boolConv, ← expect_comp_cubeMul (fun x => f x * f (cubeMul (m r) x)) (flipMask r a)]
    apply expect_congr rfl; intro x _; congr 2; funext i
    dsimp only [m,cubeMul]; cases x i <;> cases flipMask r a i <;> cases flipMask r b i <;> rfl
  have moment (S : Finset (Fin n)) : (𝔼 r, cubeChi n S (m r)) = (-1/3:ℝ)^S.card := by
    let g (i : Fin n) (u : Fin 3) : ℝ := if i ∈ S then
      cubeVal (decide (u ≠ a) == decide (u ≠ b)) else 1
    have atom i : (𝔼 u : Fin 3, g i u) = if i ∈ S then (-1/3:ℝ) else 1 := by
      by_cases e : i ∈ S
      · fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim |
          norm_num [g,e,Fintype.expect_eq_sum_div_card,Fin.sum_univ_three]
      · simp [g,e]
    have factor : (𝔼 r : Fin n → Fin 3, ∏ i, g i (r i)) = ∏ i, 𝔼 u, g i u := by
      simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,prod_const,card_univ,
        Fintype.card_fin,Fintype.card_fun,Nat.cast_pow, ← Fintype.prod_sum]
    have eq r : cubeChi n S (m r) = ∏ i, g i (r i) := by simp [m,g,cubeChi,flipMask,cubeMul]
    simp_rw [eq]; rw [factor]; simp [atom,div_pow]
  simp_rw [conv, ← sum_boolFourierCoeff_mul_cubeChi (boolConv f f) (m _),expect_sum_comm,
    ← mul_expect,moment,boolFourierCoeff_boolConv]; apply sum_congr rfl; intros; ring

/-- **Equal singleton correlations bound a not-all-equal test.**
On the uniform Boolean cube of positive dimension $n$, let $f$ be a sign table with the
same parity correlation on every singleton coordinate. At each coordinate independently
choose a fair bit and one of the three query positions uniformly. Give the other two
positions the fair bit and flip it at the chosen position. Accept unless all three table
answers agree. Writing $M$ for the mean absolute sum of $n$ independent fair signs, the
acceptance probability is at most $7/9+2M^2/(9n)$. The table need not be monotone,
balanced, or invariant under coordinate permutations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Corollary 2.59, p. 60, bounds winner probability by $7/9+2W^1/9$; Theorem
2.57 and Proposition 2.58 give asymptotic equal-singleton bounds. The finite bound in terms of
the mean absolute sign sum for the NAE test of pp. 175–176 is proved here. -/
theorem symmetric_nae_barrier {n : ℕ} [NeZero n] (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (equal : ∀ i j : Fin n, boolFourierCoeff n f {i} = boolFourierCoeff n f {j}) :
    let M := 𝔼 x : BoolCube n, |∑ i, cubeVal (x i)|
    (𝔼 r : Fin n → Fin 3, 𝔼 x : BoolCube n,
      let o := fun j : Fin 3 => f (fun i => x i == decide (r i ≠ j))
      if o 0 = o 1 ∧ o 1 = o 2 then (0:ℝ) else 1) ≤ 7/9 + 2*M^2/(9*n) := by
  classical
  intro M; let c := boolFourierCoeff n f; let L := ∑ S : Finset (Fin n) with S.card=1, c S^2
  let K := ∑ S, (-1/3:ℝ)^S.card * c S^2
  let o (r : Fin n → Fin 3) (x : BoolCube n) (j : Fin 3) := f (cubeMul x (flipMask r j))
  have score r x : (if o r x 0 = o r x 1 ∧ o r x 1 = o r x 2 then (0:ℝ) else 1) =
      3/4 - (o r x 0*o r x 1 + o r x 1*o r x 2 + o r x 0*o r x 2)/4 := by
    have s j : o r x j = 1 ∨ o r x j = -1 := hf _
    rcases s 0 with a|a <;> rcases s 1 with b|b <;> rcases s 2 with e|e <;> norm_num [a,b,e]
  change (𝔼 r, 𝔼 x, if o r x 0 = o r x 1 ∧ o r x 1 = o r x 2 then (0:ℝ) else 1) ≤ _
  have pair (a b : Fin 3) (e : a≠b) : (𝔼 r, 𝔼 x, o r x a * o r x b) = K := pair_mean f a b e
  simp_rw [score]; simp only [div_eq_mul_inv,expect_sub_distrib, ← expect_mul,expect_add_distrib,
    Fintype.expect_const,pair 0 1 (by decide),pair 1 2 (by decide),pair 0 2 (by decide)]
  have mass : ∑ S, c S^2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have e x : f x^2 = 1 := by rcases hf x with h|h <;> norm_num [h]
    simp [e]
  have other (d : ℕ) (hd : d ≠ 1) : -(1/27:ℝ) ≤ (-1/3:ℝ)^d := by
    rcases Nat.even_or_odd d with e|e
    · have := e.pow_nonneg (-(1/3:ℝ)); norm_num at *; linarith
    · have m : 3 ≤ d := by obtain ⟨a,ha⟩ := e; omega
      rw [show (-1/3:ℝ) = -(1/3) by ring,e.neg_pow];
      have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) m
      norm_num at this; linarith
  have low S : -(1/27:ℝ)*c S^2 - (8/27)*(if S.card=1 then c S^2 else 0) ≤
      (-1/3:ℝ)^S.card*c S^2 := by
    by_cases h : S.card=1
    · rw [h]; norm_num; ring_nf; rfl
    · simp only [h,ite_false,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right (other _ h) (sq_nonneg _)
  have le := sum_le_sum (s := univ) (fun S _ => low S)
  simp only [sum_sub_distrib, ← mul_sum,mass, ← sum_filter] at le
  change -(1/27:ℝ)*1 - 8/27*L ≤ K at le
  let a := c {0}
  have sa : (∑ i : Fin n, c {i}) = n*a := by
    simp_rw [show ∀ i, c {i} = a from fun i => equal i 0]; simp
  have w1 : L = n*a^2 := by
    have eq : univ.filter (fun S : Finset (Fin n) => S.card=1) =
        univ.image (fun i : Fin n => ({i}:Finset _)) := by
      ext S; simp [card_eq_one,eq_comm]
    dsimp [L]; rw [eq,sum_image (fun i _ j _ h => singleton_injective h)]
    simp_rw [show ∀ i, c {i} = a from fun i => equal i 0]; simp
  have bound : |(n:ℝ)*a| ≤ M := by
    rw [← sa]; dsimp only [c]
    simp only [boolFourierCoeff_eq_expect, ← expect_sum_comm,cubeChi,prod_singleton, ← mul_sum]
    apply (abs_expect_le _ _).trans; apply expect_le_expect; intro x _
    rcases hf x with h|h <;> simp [h]
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have sq := pow_le_pow_left₀ (abs_nonneg _) bound 2; rw [sq_abs,mul_pow] at sq
  rw [w1] at le; field_simp; nlinarith [mul_le_mul_of_nonneg_left le np.le]

end BooleanCube
