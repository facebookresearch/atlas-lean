/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.HierarchicalScalarisation
import Mathlib.Tactic.NormNum

namespace Cslib.Planning.Chimera

private def observations : Finset ℕ := {0, 1, 2, 3}

private noncomputable def f₀ : ℕ → ℝ
  | 0 => -2
  | 1 => 3
  | 2 => 0
  | 3 => 4
  | _ => 3

private noncomputable def f₁ : ℕ → ℝ
  | 0 => -3
  | 1 => 4
  | 2 => 5
  | 3 => -20
  | _ => 4

private noncomputable def f₂ : ℕ → ℝ
  | 0 => 5
  | 1 => 7
  | 2 => -20
  | 3 => -30
  | _ => 2

private noncomputable def first : Stage observations :=
  ⟨⟨0, by simp [observations]⟩, f₀, ⟨1 / 2, by constructor <;> norm_num⟩⟩

private theorem firstMin : first.minimum = -2 := by
  classical
  rw [Stage.minimum, Finset.min'_eq_iff]
  norm_num [first, observations, f₀]

private theorem firstCutoff : first.absoluteTolerance = 3 := by
  classical
  have h : (observations.image f₀).max' (first.nonempty.image _) = 4 := by
    rw [Finset.max'_eq_iff]
    norm_num [observations, f₀]
  unfold Stage.absoluteTolerance
  rw [firstMin]
  change (1 / 2 : ℝ) * ((observations.image f₀).max' _ - -2) = 3
  rw [h]
  norm_num

private theorem firstEligible : first.eligible = {0, 1, 2} := by
  apply Finset.ext
  intro x
  rw [Stage.mem_eligible, firstCutoff]
  simp only [observations, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> norm_num [first, f₀] at h <;> simp
  · rintro (rfl | rfl | rfl) <;> norm_num [first, f₀]

private noncomputable def second : Stage first.eligible :=
  ⟨by rw [firstEligible]; exact ⟨0, by simp⟩, f₁, ⟨1 / 2, by constructor <;> norm_num⟩⟩

private theorem secondMin : second.minimum = -3 := by
  classical
  rw [Stage.minimum, Finset.min'_eq_iff]
  norm_num [second, firstEligible, f₁]

private theorem secondCutoff : second.absoluteTolerance = 4 := by
  classical
  have h : (first.eligible.image f₁).max' (second.nonempty.image _) = 5 := by
    rw [Finset.max'_eq_iff]
    norm_num [firstEligible, f₁]
  unfold Stage.absoluteTolerance
  rw [secondMin]
  change (1 / 2 : ℝ) * ((first.eligible.image f₁).max' _ - -3) = 4
  rw [h]
  norm_num

private theorem secondEligible : second.eligible = {0, 1} := by
  apply Finset.ext
  intro x
  simp only [Stage.mem_eligible, secondCutoff, firstEligible, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩ <;> norm_num [second, f₁] at h <;> simp
  · rintro (rfl | rfl) <;> norm_num [second, f₁]

private noncomputable def third : Stage second.eligible :=
  ⟨by rw [secondEligible]; exact ⟨0, by simp⟩, f₂, ⟨1, by constructor <;> norm_num⟩⟩

private theorem thirdMin : third.minimum = 5 := by
  classical
  rw [Stage.minimum, Finset.min'_eq_iff]
  norm_num [third, secondEligible, f₂]

private theorem thirdCutoff : third.absoluteTolerance = 2 := by
  classical
  have h : (second.eligible.image f₂).max' (third.nonempty.image _) = 7 := by
    rw [Finset.max'_eq_iff]
    norm_num [secondEligible, f₂]
  unfold Stage.absoluteTolerance
  rw [thirdMin]
  change (1 : ℝ) * ((second.eligible.image f₂).max' _ - 5) = 2
  rw [h]
  norm_num

-- At relative tolerance 1, objective values 5 and 7 give a cutoff of 2, not 7.
-- The last eligible set is empty, yet all three extrema and the scalarisation are defined.
example : third.eligible = ∅ := by
  ext x
  simp only [Stage.mem_eligible, thirdCutoff, secondEligible, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, iff_false]
  rintro ⟨rfl | rfl, h⟩ <;> norm_num [third, f₂] at h

private noncomputable def hierarchy : Hierarchy ℕ := ⟨observations, first, second, third⟩

-- First miss, second miss after passing the first stage, and third miss after two ties.
example : hierarchy.scalarise 3 = 4 := by
  simp only [Hierarchy.scalarise, hierarchy, firstCutoff, secondCutoff, thirdCutoff, firstMin,
    secondMin, thirdMin]
  norm_num [first, second, third, f₀, f₁, f₂]

example : hierarchy.scalarise 2 = 7 := by
  simp only [Hierarchy.scalarise, hierarchy, firstCutoff, secondCutoff, thirdCutoff, firstMin,
    secondMin, thirdMin]
  norm_num [first, second, third, f₀, f₁, f₂]

example : hierarchy.scalarise 1 = 10 := by
  simp only [Hierarchy.scalarise, hierarchy, firstCutoff, secondCutoff, thirdCutoff, firstMin,
    secondMin, thirdMin]
  norm_num [first, second, third, f₀, f₁, f₂]

-- An unobserved query ties all three cutoffs and returns the shifted first objective.
example : 4 ∉ observations ∧ hierarchy.scalarise 4 = -2 := by
  simp only [Hierarchy.scalarise, hierarchy, firstCutoff, secondCutoff, thirdCutoff, firstMin,
    secondMin, thirdMin]
  norm_num [observations, first, second, third, f₀, f₁, f₂]

end Cslib.Planning.Chimera
