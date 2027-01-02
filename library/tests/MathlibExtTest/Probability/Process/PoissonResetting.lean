/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.PoissonResetting

/-! # Tests for processes under Poisson resetting -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.Probability.Process.PoissonResetting

-- With unit durations the reset epochs are `1, 2, 3, …`: at time `5/2` two resets have happened,
-- and the process follows the run `X 2` at the elapsed time `1/2`.
example {Ω E : Type*} (r : ℝ≥0) (hr : 0 < r) (X : ℕ → ℝ≥0 → Ω → E) (ω : Ω) :
    PoissonResetting.process r hr X (fun _ _ ↦ (1 : ℝ)) (5 / 2) ω = X 2 (1 / 2) ω := by
  have harr (n : ℕ) : PoissonProcess.arrivalTime (fun _ (_ : Ω) ↦ (1 : ℝ)) n ω = n := by
    simp [PoissonProcess.arrivalTime]
  have hset : {n : ℕ | PoissonProcess.arrivalTime (fun _ (_ : Ω) ↦ (1 : ℝ)) (n + 1) ω ≤
      ((5 / 2 : ℝ≥0) : ℝ)} = {0, 1} := by
    ext n
    simp only [harr, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    push_cast
    constructor
    · intro h
      have h2 : (n : ℝ) < 2 := by linarith
      have : n < 2 := by exact_mod_cast h2
      omega
    · rintro (rfl | rfl) <;> norm_num
  have hcount : PoissonProcess.count (fun _ (_ : Ω) ↦ (1 : ℝ)) (5 / 2) ω = 2 := by
    rw [PoissonProcess.count, hset]
    simp
  rw [PoissonResetting.process, hcount, harr]
  congr 1
  rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by norm_num)]
  push_cast
  norm_num

-- A process that starts in the target set has first-passage time `0`.
example {Ω E : Type*} (r : ℝ≥0) (hr : 0 < r) (X : ℕ → ℝ≥0 → Ω → E) (T : ℕ → Ω → ℝ)
    (A : Set E) (ω : Ω) (h : PoissonResetting.process r hr X T 0 ω ∈ A) :
    PoissonResetting.firstPassageTime r hr X T A ω = 0 :=
  le_antisymm (hittingAfter_le_of_mem le_rfl h) bot_le

-- The first-passage time is infinite exactly when the process never enters the target set.
example {Ω E : Type*} (r : ℝ≥0) (hr : 0 < r) (X : ℕ → ℝ≥0 → Ω → E) (T : ℕ → Ω → ℝ)
    (A : Set E) (ω : Ω) :
    PoissonResetting.firstPassageTime r hr X T A ω = ⊤ ↔
      ∀ t, PoissonResetting.process r hr X T t ω ∉ A := by
  simp [PoissonResetting.firstPassageTime, hittingAfter_eq_top_iff]

end MathlibExtTest.Probability.Process.PoissonResetting
