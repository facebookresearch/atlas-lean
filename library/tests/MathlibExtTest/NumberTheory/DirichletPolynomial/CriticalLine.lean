/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DirichletPolynomial.CriticalLine

open MetaMathlibExt.DirichletPolynomial

-- The constant term gives a nonzero moment.
example : (∫ t in (2 : ℝ)..4, ‖critical 1 (fun _ => 1) t‖ ^ 2 *
    ‖critical 1 (fun _ => 1) t‖ ^ 4) = 2 := by
  norm_num [critical]

-- The short-product and long-twist ranges overlap at a nonempty endpoint.
example (M K : ℕ) (hM : 1 ≤ M) (hK : 1 ≤ K) (h : (M : ℝ) = K ^ 2)
    {a b : ℕ → ℂ} (ha : Controlled M 0 1 a) (hb : Controlled K 0 1 b) :
    (∫ t in (M : ℝ) ^ 2 / 2..(M : ℝ) ^ 2, ‖value M a t‖ ^ 2 * ‖value K b t‖ ^ 4) ≤
      5 * (M : ℝ) ^ 2 * (1 + Real.log ((M : ℝ) ^ 2)) ^ (17 : ℕ) := by
  have hprod : (M : ℝ) * (K : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by rw [← h, sq]
  have ht := twisted_fourth_short hM hK hprod zero_le_one zero_le_one ha hb
  norm_num only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.reducePow, Nat.reduceAdd] at ht
  exact ht

-- The length majorant covers some products longer than U, but not all K up to sqrt U.
example : let U : ℝ := 64
          let V := U + 4 ^ 2 * Real.sqrt U
          U < 4 * 6 ^ 2 ∧ 4 * 6 ^ 2 ≤ V ∧ V < 4 * 8 ^ 2 ∧ (8 : ℝ) ^ 2 ≤ U := by
  have h : Real.sqrt 64 = 8 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  norm_num [h]

-- The coefficient bound controls the critical-line weight, not just the raw amplitude.
example : ¬ Controlled 2 0 1 (fun _ => 1) := by
  intro h
  have h₂ := h 2 (by decide)
  norm_num at h₂
