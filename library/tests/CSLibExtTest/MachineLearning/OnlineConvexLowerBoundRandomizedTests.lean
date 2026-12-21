/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OnlineConvexLowerBoundRandomized

/-!
# Tests for the online convex optimization lower bound against randomized algorithms

* With a single seed of weight `1`, the bound is that of deterministic algorithms.
* A fair coin between two deterministic algorithms: some sign sequence makes the average of their
  regrets at least the bound.
-/

namespace CSLibExtTest.MachineLearning.OnlineConvexLowerBoundRandomized

open Cslib.MachineLearning.OnlineConvexLowerBound

-- One seed of weight `1`: the bound for a deterministic algorithm.
example (T : ℕ) (A : ∀ t : ℕ, (Fin t → Bool) → ℝ) (D G : ℝ) (hT : 0 < T) (hD : 0 < D)
    (hG : 0 < G) (hA : ∀ (t : ℕ) (s : Fin t → Bool), |A t s| ≤ D / 2) :
    ∃ σ : Fin T → Bool, (D * G / 2) * Real.sqrt ((T : ℝ) / 3) ≤ regret T A D G σ := by
  simpa using oco_lower_bound_randomized (Ω := Unit) T (fun _ => A) (fun _ => 1) D G hT hD hG
    (fun _ => hA) (fun _ => zero_le_one) (by simp)

-- A fair coin between two deterministic algorithms.
example (T : ℕ) (A₀ A₁ : ∀ t : ℕ, (Fin t → Bool) → ℝ) (D G : ℝ) (hT : 0 < T) (hD : 0 < D)
    (hG : 0 < G) (h₀ : ∀ (t : ℕ) (s : Fin t → Bool), |A₀ t s| ≤ D / 2)
    (h₁ : ∀ (t : ℕ) (s : Fin t → Bool), |A₁ t s| ≤ D / 2) :
    ∃ σ : Fin T → Bool, (D * G / 2) * Real.sqrt ((T : ℝ) / 3) ≤
      (regret T A₀ D G σ + regret T A₁ D G σ) / 2 := by
  obtain ⟨σ, hσ⟩ := oco_lower_bound_randomized (Ω := Bool) T (fun b => if b then A₁ else A₀)
    (fun _ => 1 / 2) D G hT hD hG (fun b => by cases b <;> simpa) (fun _ => by norm_num)
    (by norm_num)
  refine ⟨σ, hσ.trans_eq ?_⟩
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

end CSLibExtTest.MachineLearning.OnlineConvexLowerBoundRandomized
