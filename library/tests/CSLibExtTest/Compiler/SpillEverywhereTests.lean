/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Compiler.SpillEverywhere

/-! # Register pressure with and without holes -/

namespace Cslib.Compiler.SpillEverywhere

-- Two variables with identical live intervals from 0 through 2.
private noncomputable def two : Problem (Fin 2) where
  graph := ⊤
  kind := Or.inl ⟨fun _ => 0, fun _ => 2, fun _ => by simp, fun x y => by simp⟩
  weight _ := 1
  nonneg _ := zero_le_one

private def ranges : LiveRanges two.graph ℕ where
  live _ p := p ≤ 2
  definition _ := 0
  usedAt _ p := p = 2
  live_definition _ := by decide
  live_use _ p h := le_of_eq h
  adj_iff x y := by
    change x ≠ y ↔ x ≠ y ∧ ∃ p : ℕ, p ≤ 2 ∧ p ≤ 2
    exact ⟨fun h => ⟨h, 0, by decide, by decide⟩, And.left⟩

example : cost two Finset.univ = 2 := by
  rw [cost_eq_card two (fun _ => rfl)]
  simp

example : ∃ W, IsOptimalFewRegisters 1 two W := exists_optimal two 1

example : ∃ W, IsIncremental two W := exists_optimal two (two.graph.cliqueNum - 1)

example (W : Finset (Fin 2)) : IsOptimalDecrease 3 two W ↔ IsOptimal two 0 W := by
  have h : two.graph.cliqueNum = 2 := by
    change (⊤ : SimpleGraph (Fin 2)).cliqueNum = 2
    simp [SimpleGraph.cliqueNum_top]
  rw [IsOptimalDecrease, h]

example : remainingPressure two Finset.univ = 0 := by
  simp [remainingPressure]

example : ranges.Occupies ∅ 0 1 := ⟨Nat.le_succ 1, Or.inl (Finset.notMem_empty _)⟩

example : ¬ ranges.Occupies Finset.univ 0 1 := by
  rw [ranges.occupies_of_mem (Finset.mem_univ _) 1]
  simp [ranges]

example : ranges.Occupies Finset.univ 0 2 :=
  (ranges.occupies_of_mem (Finset.mem_univ _) 2).mpr (Or.inr rfl)

-- Even spilling both variables leaves both definition sites occupied at point 0.
example : ¬ IsOptimalWithHoles two ranges 1 Finset.univ := by
  intro h
  have hb : {v | ranges.Occupies Finset.univ v 0}.ncard ≤ 1 := h.1 0
  have hall : {v | ranges.Occupies Finset.univ v 0} = Set.univ := by
    exact Set.eq_univ_of_forall fun v =>
      (ranges.occupies_of_mem (Finset.mem_univ v) 0).mpr (Or.inl rfl)
  simp [hall] at hb

end Cslib.Compiler.SpillEverywhere
