/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.MatrixCompletion

/-!
# Tests for exact matrix completion

For a square rank-one matrix with unit singular value, a positive counting bound gives an
actual observation set, not just a lower bound on a real-valued expression.
-/

open Matrix Finset MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
open MathlibExt.LinearAlgebra.MatrixCompletionWanted

example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n m : ℕ) (U V : Matrix (Fin n) (Fin 1) ℝ),
    Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ i, (n : ℝ) * ∑ k, U i k ^ 2 ≤ 1) →
    (∀ j, (n : ℝ) * ∑ k, V j k ^ 2 ≤ 1) →
    (∀ i j, |(U * Vᵀ) i j| ≤ √(1 / ((n : ℝ) * n))) → m ≤ n * n →
    C * max 1 ((n : ℝ) ^ ((1 : ℝ) / 4)) * n * (3 * Real.log n) ≤ m →
    c * (n : ℝ) ^ (-(3 : ℝ)) < 1 → ∃ Ω : Finset (Fin n × Fin n), Ω.card = m ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, (∀ p ∈ Ω, X p.1 p.2 = (U * Vᵀ) p.1 p.2) →
        X ≠ U * Vᵀ → nuclearNorm (U * Vᵀ) < nuclearNorm X := by
  classical
  obtain ⟨C, c, hC, hc, h⟩ := exists_card_filter_unique_nuclearNorm_min
  refine ⟨C, c, hC, hc, ?_⟩
  intro n m U V hU hV hcu hcv he hm hsize hpos
  have hh := h n n 1 U V (fun _ => 1) 1 1 3 m le_rfl hU hV (fun _ => one_pos)
    (by simpa using hcu) (by simpa using hcv) le_rfl (by simpa using he) (by norm_num)
    (by simpa using hsize)
  have hcount : (0 : ℝ) < (1 - c * (n : ℝ) ^ (-(3 : ℝ))) * ((n * n).choose m : ℝ) :=
    mul_pos (sub_pos.mpr hpos) (Nat.cast_pos.mpr (Nat.choose_pos hm))
  simp only [max_self, show (diagonal fun _ : Fin 1 => (1 : ℝ)) = 1 from rfl, Matrix.mul_one] at hh
  obtain ⟨Ω, hΩ⟩ := card_pos.mp (Nat.cast_pos.mp (hcount.trans_le hh))
  exact ⟨Ω, (mem_filter.mp hΩ).2⟩
