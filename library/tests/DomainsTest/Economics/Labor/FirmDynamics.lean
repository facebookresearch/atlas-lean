/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.FirmDynamics

/-!
# Tests for planning with firm dynamics
-/

noncomputable section

open Domains.Economics.Labor.FirmDynamics

variable {X Z : Finset ℝ} (E : Economy X Z)

-- The first transition uses the initial distribution and the row of the initial shock.
example (z : History Z 1) :
    E.historyProbability z = E.ψ₀.weights (z 0) * (E.ψ (z 0)).weights (z 1) := by
  simp [Economy.historyProbability]

-- For the same idiosyncratic draw, the next cohort's mass and employment do not depend
-- on the next aggregate shock. Its probability belongs in the welfare sum only.
example (A : Allocation X Z) (h : Feasible E A) {a t : ℕ}
    (x : History X a) (z : History Z t) (x' : X) (z₁ z₂ : Z) :
    let c := A.cohort (Fin.snoc x x') (Fin.snoc z z₁)
    let d := A.cohort (Fin.snoc x x') (Fin.snoc z z₂)
    c.mass = d.mass ∧ c.labor = d.labor := by
  have h₁ := h.transition x z x' z₁
  have h₂ := h.transition x z x' z₂
  exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

-- With no incumbents, choosing zero entry is feasible. Even for empty cohorts we specify legal
-- decisions: full exit and separation, no recruitment and zero fill probability.
private def emptyPlan (X Z : Finset ℝ) : Allocation X Z where
  entry _ := 0
  cohort _ _ := ⟨0, 0, 1, 1, 0, 0⟩

example (h : ∀ {a} (x : History X (a + 1)) (z : History Z 0), E.initial x z = 0) :
    Feasible E (emptyPlan X Z) := by
  constructor
  · intros; exact le_rfl
  · intros
    exact ⟨le_rfl, le_rfl, ⟨E.exit_floor.2, le_rfl⟩, ⟨E.separation_floor.2, le_rfl⟩,
      le_rfl, le_rfl, zero_lt_one⟩
  · intro a x z
    simp [emptyPlan, h x z]
  · intro t x z
    simp [emptyPlan]
  · intro a t x z x' z'
    simp [emptyPlan]
  · intro t z
    refine ⟨0, zero_le_one, ?_⟩
    simp [emptyPlan]

example : HasWelfare E (emptyPlan X Z) 0 := by
  refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
  · intros; simp [emptyPlan]
  · simp [emptyPlan]

-- A fill probability of one is excluded even when the corresponding firm mass is zero.
example (A : Allocation X Z) (h : IsPlanningSolution E A) {a t : ℕ}
    (x : History X a) (z : History Z t) : (A.cohort x z).fill ≠ 1 :=
  (h.1.bounds x z).2.2.2.2.2.2.ne
