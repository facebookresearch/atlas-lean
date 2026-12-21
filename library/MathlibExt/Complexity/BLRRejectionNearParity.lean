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
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **BLR rejection near a specified parity.** For a sign-valued function at relative distance
$\delta$ from a parity, the three-query BLR linearity test rejects with probability at least
$3\delta-10\delta^2+8\delta^3$. The distance is to the specified parity, which need not be the
closest one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 1.28(a–b), p. 38, asks for the coefficient estimate away from a
specified parity and the resulting BLR lower bound $3\delta-10\delta^2+8\delta^3$. The
rejection estimate is proved here. -/
theorem blr_reject_ge_cubic {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (S : Finset (Fin n)) : let δ := boolDist f (cubeChi n S)
    3 * δ - 10 * δ ^ 2 + 8 * δ ^ 3 ≤ 1 - blrAcceptProb f := by
  classical
  let a := boolFourierCoeff n f
  let δ := boolDist f (cubeChi n S)
  have val : a S = 1 - 2 * δ := by dsimp [a, δ]; rw [boolDist_cubeChi_eq hf]; ring
  have off (T : Finset (Fin n)) (ht : T ≠ S) : |a T| ≤ 2 * δ := by
    let D (x : BoolCube n) := (f x - cubeChi n S x) * cubeChi n T x
    have he : a T = 𝔼 x, D x := by
      have h := boolFourierCoeff_sub f (cubeChi n S) T
      simp only [boolFourierCoeff_cubeChi, ht.symm, ite_false, sub_zero] at h
      rw [boolFourierCoeff_eq_expect] at h
      exact h.symm
    rw [he]
    refine (abs_expect_le univ D).trans ?_
    change _ ≤ 2 * 𝔼 x, if f x ≠ cubeChi n S x then (1 : ℝ) else 0
    rw [mul_expect]
    apply expect_le_expect
    intro x _
    rcases hf x with h | h <;> rcases cubeChi_eq_one_or_neg_one S x with hs | hs <;>
      rcases cubeChi_eq_one_or_neg_one T x with ht | ht <;> norm_num [D, h, hs, ht]
  have total : ∑ T, a T ^ 2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have ones (x) : f x ^ 2 = 1 := by rcases hf x with h | h <;> norm_num [h]
    simp [ones]
  let rest := (univ : Finset (Finset (Fin n))).erase S
  have outside : ∑ T ∈ rest, a T ^ 3 ≤ 2 * δ * ∑ T ∈ rest, a T ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro T hT
    rw [pow_succ, mul_comm (a T ^ 2)]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (off T (ne_of_mem_erase hT)))
      (sq_nonneg _)
  have square := sum_erase_add (s := univ) (fun T => a T ^ 2) (mem_univ S)
  have cube := sum_erase_add (s := univ) (fun T => a T ^ 3) (mem_univ S)
  rw [total, val] at square
  rw [val] at cube
  change ∑ T ∈ rest, a T ^ 2 + _ = _ at square
  have hr : ∑ T ∈ rest, a T ^ 2 = 1 - (1 - 2 * δ) ^ 2 := by linarith
  rw [hr] at outside
  change 3 * δ - 10 * δ ^ 2 + 8 * δ ^ 3 ≤ 1 - blrAcceptProb f
  rw [blrAcceptProb_eq hf]
  change _ ≤ 1 - (1 / 2 + 1 / 2 * ∑ T, a T ^ 3)
  change (∑ T ∈ rest, a T ^ 3) + _ = _ at cube
  nlinarith

end BooleanCube
