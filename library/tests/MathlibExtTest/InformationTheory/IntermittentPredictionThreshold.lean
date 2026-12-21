/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IntermittentPredictionThreshold
import Mathlib.Tactic

open InformationTheory

-- Squaring the prediction gain gives four for the second-moment recursion.
-- At miss probability 1/3 the mean stays bounded while the second moment grows.
example (M S : ℕ → ℝ) (m₀ : M 0 = 0) (s₀ : S 0 = 0)
    (m : ∀ n, M (n+1) = (2*M n+1)/3)
    (s : ∀ n, S (n+1) = (4*S n+4*M n+1)/3) :
    (∃ B : ℝ, ∀ n, M n ≤ B) ∧ (∀ n : ℕ, (n:ℝ)/3 ≤ S n) := by
  have h := intermittent_prediction_threshold 2 (1/3) (by norm_num)
    (by constructor <;> norm_num) M S m₀ s₀
    (fun n => by rw [m]; ring) (fun n => by rw [s]; ring)
  refine ⟨h.2.1.mpr (by norm_num),?_⟩
  intro n; have lower := h.2.2.2.2.2 (by norm_num) n
  linarith only [lower]
