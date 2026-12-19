/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Integer weights for strict polynomial thresholds.** A Boolean sign function strictly
separated from zero by a real combination of a specified collection of parity monomials
admits integer coefficients on that same collection with the same strict signs. In particular,
the maximum degree need not increase.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.1(a–b), p. 134, asks for integer-weight representations of linear
and degree-bounded polynomial threshold functions. The strict integer separator using the same
supplied family of parity monomials is proved here. -/
theorem integer_threshold_weights {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (F : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ)
    (sep : ∀ x, 0 < f x * ∑ S ∈ F, w S * cubeChi n S x) :
    ∃ z : Finset (Fin n) → ℤ, ∀ x, 0 < f x * ∑ S ∈ F, (z S : ℝ) * cubeChi n S x := by
  classical
  let m x := f x * ∑ S ∈ F, w S * cubeChi n S x
  obtain ⟨a,_,least⟩ := exists_min_image univ m univ_nonempty
  let K := ((F.card : ℝ)+1) / m a
  have ha : 0 < m a := sep a
  have pos : 0 < K := div_pos (by positivity) ha
  have margin x : (F.card : ℝ) + 1 ≤ K * m x := by
    calc _ = K * m a := (div_mul_cancel₀ _ ha.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (least x (mem_univ _)) pos.le
  refine ⟨fun S => ⌊K*w S⌋,fun x => ?_⟩
  have one (S) : f x * (K*w S * cubeChi n S x) ≤ f x * ((⌊K*w S⌋ : ℝ) * cubeChi n S x) + 1 := by
    have l := Int.floor_le (K*w S); have u := Int.lt_floor_add_one (K*w S)
    rcases hf x with e|e <;> rcases cubeChi_eq_one_or_neg_one S x with t|t <;>
      rw [e,t] <;> linarith
  have total := sum_le_sum (s := F) fun S _ => one S
  have norm : (∑ S ∈ F, f x * (K * w S * cubeChi n S x)) = K * m x := by
    simp only [m,mul_sum]; apply sum_congr rfl; intro S _; ring
  rw [norm,sum_add_distrib, ← mul_sum] at total
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  linarith [margin x]

end BooleanCube
