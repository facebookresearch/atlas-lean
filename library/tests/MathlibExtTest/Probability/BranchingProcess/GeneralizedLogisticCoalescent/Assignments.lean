/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Assignments

open Finset ProbabilityTheory.SizeDependentBranching
open scoped ENNReal

-- A single occupied label carries the weight of the entire block.
example (f : Finset (Fin 2) → ℝ≥0∞) :
    ∏ b ∈ (⊤ : Finpartition (univ : Finset (Fin 2))).parts, f b = f univ := by
  let A : Finset (List ℕ) := {[]}
  let x : Fin 2 → A := fun _ ↦ ⟨[], mem_singleton_self _⟩
  have he := Splitting.prod_blocks (x := x) (by simp [A, IsAntichain])
    (ancestralPartition_root (fun _ ↦ [])) f
  have hc : 1 ≤ (⊤ : Finpartition (univ : Finset (Fin 2))).parts.card :=
    card_pos.mpr (Finpartition.parts_nonempty _ (by decide))
  have hg (a : A) : univ.filter (fun i ↦ x i = a) = univ := by
    obtain ⟨a, ha⟩ := a
    obtain rfl := mem_singleton.mp ha
    simp [x]
  simp_rw [hg] at he
  simpa [A, Nat.sub_eq_zero_of_le hc] using he.symm
