/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.BalancedStateBreakdown
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Column signs and the excitatory-population hypothesis -/

namespace DomainsTest.Biology.Neuroscience.BalancedStateBreakdown

open Matrix WantedExt.Biology.Neuroscience.BalancedStateBreakdownWanted

private abbrev W : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, -1]

-- The columns, not the rows, obey Dale's law; the first column need not be strictly positive.
example : Set.Infinite {X : Fin 2 → ℝ | (∀ a, 0 < X a) ∧ ∃ a, (-(W⁻¹ *ᵥ X)) a < 0} := by
  apply infinite_pos_stimulus_neg_rate 2 W
  · norm_num [W, det_fin_two]
  · intro b
    fin_cases b
    · left; intro a; fin_cases a <;> norm_num [W]
    · right; intro a; fin_cases a <;> norm_num [W]
  · intro b
    exact ⟨0, by fin_cases b <;> norm_num [W]⟩
  · exact ⟨0, 0, by norm_num [W]⟩

-- With only inhibitory columns, even a nonsingular matrix can give no negative rate at all.
example (n : ℕ) (X : Fin n → ℝ) (hX : ∀ a, 0 < X a) :
    ¬ ∃ a, (-((-(1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ X)) a < 0 := by
  have hinv : (-(1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = -1 := inv_eq_left_inv (by simp)
  rintro ⟨a, ha⟩
  rw [hinv, neg_mulVec, one_mulVec, neg_neg] at ha
  exact (hX a).not_gt ha

end DomainsTest.Biology.Neuroscience.BalancedStateBreakdown
