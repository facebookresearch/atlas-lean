/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.Exp3P

/-! Tests for the Exp3.P sampling law and the bonus on both played and unplayed arms. -/

namespace CSLibExtTest.Exp3P

open Cslib.MachineLearning.Bandit.Adversarial

variable (T : ℕ+) (α : Set.Ioi (0 : ℝ)) (γ : Set.Ioc (0 : ℝ) 1)

-- With one arm the first draw is certain.
example (h : Fin 0 → Fin 1 × ℝ) : (exp3P T α γ 0 h 0).toReal = 1 := by
  rw [exp3P_zero_apply_toReal]
  norm_num

-- A positive chance of playing any arm survives every history.
example {k t : ℕ} [NeZero k] (h : Fin t → Fin k × ℝ) (j : Fin k) :
    0 < (exp3P T α γ t h j).toReal := by
  exact (div_pos γ.2.1 (Nat.cast_pos.mpr (NeZero.pos k))).trans_le (exp3P_prob_ge T α γ t h j)

-- Full mixing remains uniform even after the horizon.
example (h : Fin 2 → Fin 2 × ℝ) (j : Fin 2) :
    (exp3P 1 α ⟨1, by constructor <;> norm_num⟩ 2 h j).toReal = 1 / 2 := by
  rw [exp3P_apply_toReal]
  norm_num

-- With two arms and horizon two, the first-round bonus is one for both arms.
-- Drawing arm zero and observing reward one adds an estimate of two only for that arm.
example (h : Fin 0 → Fin 2 × ℝ) (j : Fin 2) :
    let a : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
    let g : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
    exp3PWeight 2 a g 1 (Fin.snoc h (0, 1)) j =
      Real.exp (1 / 6) * Real.exp (if j = 0 then 1 / 4 else 1 / 12) := by
  dsimp only
  rw [exp3PWeight_snoc]
  simp only [importanceEstimate, exp3P_zero_apply_toReal, exp3PWeight_zero]
  have hs : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  split <;> norm_num [hs]

end CSLibExtTest.Exp3P
