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
import MathlibExt.Analysis.Fourier.BooleanCubeFKN
import MathlibExt.Complexity.BlrNaeDictatorTest
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **The not-all-equal test detects both signs of dictatorship.**
There is a universal positive constant $C$. For every $n>0$ and sign-valued truth table
on the $n$-cube, choose independently at each coordinate a fair common bit and one uniform
exceptional position among three; reverse that bit in the exceptional position. Let $p$
be the probability that the three resulting function values all agree. The sum of squared
singleton Fourier coefficients is at least $1-9p/2$, and some coordinate or its negation
disagrees with the table on a fraction at most $Cp$ of the inputs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 7.5, p. 176, and Corollary 2.60, p. 60. -/
theorem nae_signed_dictator : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ f : BoolCube n → ℝ,
    (∀ x, f x = 1 ∨ f x = -1) →
    let p := 𝔼 r : Fin n → Fin 3 × Bool,
      let v := fun j : Fin 3 => f (fun i => if (r i).1=j then !(r i).2 else (r i).2)
      if v 0=v 1 ∧ v 1=v 2 then (1:ℝ) else 0
    1-9*p/2 ≤ ∑ S : Finset (Fin n) with S.card=1, boolFourierCoeff n f S^2 ∧
      ∃ i : Fin n, boolDist f (fun x => cubeVal (x i)) ≤ C*p ∨
        boolDist f (fun x => -cubeVal (x i)) ≤ C*p := by
  obtain ⟨c,hc⟩ := fkn_theorem
  refine ⟨(1+|c|)*9/2,by positivity,fun n hn f sign => ?_⟩
  let a := boolFourierCoeff n f
  let W := ∑ S : Finset (Fin n) with S.card=1, a S^2
  have norm : ∑ S, a S^2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; have one x : f x^2=1 := by
      rcases sign x with h|h <;> simp [h]
    simp [one]
  intro p
  have formula := naeReject_eq f sign
  change p = (1+3*∑ S, (-1/3:ℝ)^S.card*a S^2)/4 at formula
  have lower (d : ℕ) (hd : d ≠ 1) : -1/27 ≤ (-1/3:ℝ)^d := by
    by_cases h : d < 3
    · interval_cases d <;> norm_num at *
    · have bound := pow_le_pow_of_le_one (a := (1/3:ℝ)) (by norm_num) (by norm_num) (by omega : 3≤d)
      have abs := neg_abs_le ((-1/3:ℝ)^d); rw [abs_pow] at abs; norm_num at bound abs ⊢; linarith
  have each S : -(a S^2)/27 - (8/27)*(if S.card=1 then a S^2 else 0) ≤ (-1/3:ℝ)^S.card*a S^2 := by
    by_cases h : S.card=1
    · rw [h]; simp; ring_nf; rfl
    · simp only [h,ite_false,mul_zero,sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_right (lower _ h) (sq_nonneg (a S))]
  have mass := sum_le_sum (s := univ) (fun S _ => each S)
  simp only [sum_sub_distrib,div_eq_mul_inv, ← sum_mul,sum_neg_distrib, ← mul_sum,
    ← sum_filter,norm] at mass
  change -1*27⁻¹ - (8*27⁻¹)*W ≤ _ at mass
  have w : 1-9*p/2 ≤ W := by linarith
  obtain ⟨i,hi⟩ := hc n hn f sign (9*p/2) w
  have pos : 0 ≤ p := by apply expect_nonneg; intro r _; dsimp only; split <;> norm_num
  have big : c*(9*p/2) ≤ (1+|c|)*9/2*p := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) pos]
  exact ⟨w,i,hi.imp (·.trans big) (·.trans big)⟩

end BooleanCube
