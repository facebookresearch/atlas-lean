/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.FitzGeraldHornNecessity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix

-- At order four, 3/2 is above one but still below the critical exponent two.
-- The same rank-two matrices fail at 3/2 and pass at two. They can be chosen
-- arbitrarily close, entry by entry, to the all-ones matrix.
example (ε : ℝ) (hε : 0 < ε) : ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
    A.PosSemidef ∧ A.rank = 2 ∧ (∀ i j, 1 < A i j ∧ A i j < 1 + ε) ∧
    ¬ (A.map (fun a ↦ a ^ (3 / 2 : ℝ))).PosSemidef ∧ (A.map (fun a ↦ a ^ 2)).PosSemidef := by
  have frac : ∀ k : ℕ, (3 / 2 : ℝ) ≠ k := by
    intro k eq
    have : 2 * k = 3 := by exact_mod_cast (show (2 : ℝ) * k = 3 by linarith)
    omega
  obtain ⟨δ, hδ, bad⟩ := rank_two_counterexamples_entrywise_rpow (n := 4) (3 / 2)
    (by norm_num) (by norm_num) frac
  let t := min δ (ε / 16) / 2
  have hm : 0 < min δ (ε / 16) := lt_min hδ (by positivity)
  have ht : 0 < t := half_pos hm
  have a : t < δ := (half_lt_self hm).trans_le (min_le_left ..)
  have b : t < ε / 16 := (half_lt_self hm).trans_le (min_le_right ..)
  let A : Matrix (Fin 4) (Fin 4) ℝ := of fun i j ↦
    1 + t * (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))
  obtain ⟨ps, rk, _, no⟩ := bad t ht a
  refine ⟨A, ps, rk, ?_, no, ?_⟩
  · intro i j
    have small (k : Fin 4) : (k.val : ℝ) + 1 ≤ 4 := by exact_mod_cast k.isLt
    have hi : 0 ≤ (i.val : ℝ) + 1 := by positivity
    have hj : 0 ≤ (j.val : ℝ) + 1 := by positivity
    have upper := mul_le_mul (small i) (small j) hj (by norm_num : (0 : ℝ) ≤ 4)
    dsimp [A]; constructor
    · have : 0 < t * (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1)) := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_left upper ht.le; linarith
  · have sq : A.map (fun a ↦ a ^ 2) = A ⊙ A := by ext i j; simp [hadamard_apply, pow_two]
    rw [sq]; exact ps.hadamard ps
