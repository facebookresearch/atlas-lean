/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionField.SelbergDelangePow

/-!
# The Selberg–Delange bound at a pole of Gamma

At `z = 0` the main term vanishes and the convolution reduces to `B 0 n`.
-/

open MetaMathlibExt

example (q : ℝ) (hq : 1 < q) (h : ℕ) (hh : 1 ≤ h) (ξ : ℂ) (hξ : IsPrimitiveRoot ξ h)
    (A : ℝ) (hA : 0 < A) (B : ℂ → ℕ → ℂ)
    (hB : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ A →
      Summable (fun n : ℕ => ‖B z n‖ * ((n : ℝ) + 1) ^ (2 * A + 2) / q ^ ((n : ℝ) / h)) ∧
        ∑' n : ℕ, ‖B z n‖ * ((n : ℝ) + 1) ^ (2 * A + 2) / q ^ ((n : ℝ) / h) ≤ M) :
    ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ‖B 0 n‖ ≤ K * q ^ ((n : ℝ) / h) * (n : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨K, hK⟩ := selbergDelange_functionField_pow q hq h hh ξ hξ A hA B _
    (fun _ _ => rfl) hB
  refine ⟨K, fun n hn => ?_⟩
  have hb := hK 0 (by simpa using hA.le) n hn
  rw [Finset.sum_eq_single_of_mem n (by simp)] at hb
  · simpa [Complex.Gamma_zero] using hb
  · intro a ha hne
    obtain ⟨ha', hd⟩ := Finset.mem_filter.mp ha
    have hlt := Finset.mem_range.mp ha'
    have hm : (n - a) / h ≠ 0 := by
      intro he
      have := Nat.mul_div_cancel' hd
      rw [he, mul_zero] at this
      omega
    simp [hm]
