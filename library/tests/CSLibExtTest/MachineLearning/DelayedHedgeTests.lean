/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DelayedHedge

/-! # Tests for `CSLibExt.MachineLearning.DelayedHedge` -/

namespace CSLibExtTest.MachineLearning.DelayedHedge

open Finset Real Cslib.MachineLearning.Hedge

variable {n : ℕ}

-- Test section: with no delay, the forecaster plays Hedge's normalized weights on all earlier
-- rounds.
example (η : ℝ) (ℓ : ℕ → Fin n → ℝ) (t : ℕ) (j : Fin n) :
    delayedHedge η 0 ℓ t j =
      weights η ((List.range t).map ℓ) (fun _ => 1) j /
        total (weights η ((List.range t).map ℓ) (fun _ => 1)) := by
  have hall : ((List.range t).filter fun s => s % (0 + 1) = t % (0 + 1)) = List.range t :=
    List.filter_eq_self.2 fun s _ => by simp [Nat.mod_one]
  simp only [delayedHedge, hall]

-- Test section: no loss is available in the first `D + 1` rounds, so the forecaster plays the
-- uniform distribution there.
example (η : ℝ) (D : ℕ) (ℓ : ℕ → Fin 2 → ℝ) (t : ℕ) (ht : t ≤ D) (j : Fin 2) :
    delayedHedge η D ℓ t j = 1 / 2 := by
  have hnil : ((List.range t).filter fun s => s % (D + 1) = t % (D + 1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    rw [List.mem_range] at hs
    rw [Nat.mod_eq_of_lt (by omega : s < D + 1), Nat.mod_eq_of_lt (by omega : t < D + 1)]
    simp only [decide_eq_true_eq]
    omega
  simp only [delayedHedge, hnil, List.map_nil, weights, total]
  norm_num

-- Test section: the regret bound with delay `1` doubles the `log n / η` term of Hedge.
example [NeZero n] (ℓ : ℕ → Fin n → ℝ) (T : ℕ) (hℓ : ∀ t < T, ∀ j, ℓ t j ∈ Set.Icc (0 : ℝ) 1)
    (η : ℝ) (hη : 0 < η) (i : Fin n) :
    ∑ t ∈ range T, ∑ j, delayedHedge η 1 ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + 2 * log n / η + η * T / 8 := by
  have h := (delayedHedge_regret_le 1 ℓ T hℓ).2.2.1 η hη i
  norm_num at h ⊢
  linarith

-- Test section: the tuned bound for two experts and delay `1`.
example (ℓ : ℕ → Fin 2 → ℝ) (T : ℕ) (hℓ : ∀ t < T, ∀ j, ℓ t j ∈ Set.Icc (0 : ℝ) 1) (hT : 0 < T)
    (i : Fin 2) :
    ∑ t ∈ range T, ∑ j, delayedHedge (√(8 * (1 + 1) * log 2 / T)) 1 ℓ t j * ℓ t j -
        ∑ t ∈ range T, ℓ t i ≤ √((1 + 1) * T * log 2 / 2) := by
  have h := (delayedHedge_regret_le 1 ℓ T hℓ).2.2.2 (by norm_num) hT i
  norm_num at h ⊢
  exact h

end CSLibExtTest.MachineLearning.DelayedHedge
