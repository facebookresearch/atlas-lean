/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.StableModelsMinimal

/-!
# Tests for stable-model minimality

These examples use `Cslib.LogicProgramming.NormalProgram.isMinimalModel_of_isStableModel`
to classify the counterexample's models and reject proper supersets of its minimal models.
A separate definite program exercises a positive prerequisite and the general implication
from stability to minimality.
-/

namespace CSLibExtTest.Logic.StableModelsMinimal

open Cslib.LogicProgramming Cslib.LogicProgramming.NormalProgram
open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

private def counterexample : NormalProgram ℕ := {⟨0, ∅, {1}⟩, ⟨1, ∅, {2}⟩}

example (I : Set ℕ) :
    Minimal counterexample.IsModel I ↔ I = {1} ∨ I = {0, 2} := by
  constructor
  · exact isMinimalModel_of_isStableModel.2.2.2.2.2.1 I
  · rintro (rfl | rfl)
    · exact isMinimalModel_of_isStableModel.2.1
    · exact isMinimalModel_of_isStableModel.2.2.1

example (M : Finset ℕ) :
    IsStableModel counterexample.toStableModelInstance M ↔ M = {1} := by
  constructor
  · exact isMinimalModel_of_isStableModel.2.2.2.2.2.2 M
  · rintro rfl
    exact isMinimalModel_of_isStableModel.2.2.2.1

example : ¬IsStableModel counterexample.toStableModelInstance ({0, 2} : Finset ℕ) :=
  isMinimalModel_of_isStableModel.2.2.2.2.1

example : counterexample.IsModel ({1, 7} : Set ℕ) := by
  simp [counterexample, IsModel, GroundRule.Satisfies, GroundRule.BodyHolds]

example : ¬Minimal counterexample.IsModel ({1, 7} : Set ℕ) := by
  intro h
  rcases isMinimalModel_of_isStableModel.2.2.2.2.2.1 ({1, 7} : Set ℕ) h with h | h
  · have hm : 7 ∈ ({1} : Set ℕ) := h ▸ (by simp : 7 ∈ ({1, 7} : Set ℕ))
    simp at hm
  · have hm : 1 ∈ ({0, 2} : Set ℕ) := h ▸ (by simp : 1 ∈ ({1, 7} : Set ℕ))
    simp at hm

private def positiveProgram : NormalProgram ℕ := {⟨0, ∅, ∅⟩, ⟨1, {0}, ∅⟩}

private theorem positive_derive (S : Finset ℕ) (x : ℕ) :
    x ∈ Cslib.Algorithms.SAT.Horn.derive (reduct positiveProgram.toStableModelInstance {0, 1}) S ↔
      x = 0 ∨ (0 ∈ S ∧ x = 1) := by
  rw [Cslib.Algorithms.SAT.Horn.mem_derive]
  constructor
  · rintro ⟨C, hC, hb, hx⟩
    have hc : C = [(0, true)] ∨ C = [(1, true), (0, false)] := by
      simp only [reduct, toStableModelInstance, List.mem_map, List.mem_filter,
        List.all_eq_true, Finset.mem_toList] at hC
      obtain ⟨r, ⟨hr, _⟩, he⟩ := hC
      have hr' : r = (0, [], []) ∨ r = (1, [0], []) := by
        simpa [positiveProgram, eq_comm] using hr
      rcases hr' with rfl | rfl
      · exact Or.inl (by simpa using he.symm)
      · exact Or.inr (by simpa using he.symm)
    rcases hc with rfl | rfl
    · exact Or.inl (by simpa using hx)
    · exact Or.inr ⟨by simpa using hb, by simpa using hx⟩
  · rintro (rfl | ⟨h0, rfl⟩)
    · refine ⟨[(0, true)], ?_, by simp, by simp⟩
      simp only [reduct, toStableModelInstance, List.mem_map, List.mem_filter,
        List.all_eq_true, Finset.mem_toList]
      exact ⟨(0, [], []), ⟨by simp [positiveProgram], by simp⟩, by simp⟩
    · refine ⟨[(1, true), (0, false)], ?_, by simpa using h0, by simp⟩
      simp only [reduct, toStableModelInstance, List.mem_map, List.mem_filter,
        List.all_eq_true, Finset.mem_toList]
      exact ⟨(1, [0], []), ⟨by simp [positiveProgram], by simp⟩, by simp⟩

private theorem positive_stable :
    IsStableModel positiveProgram.toStableModelInstance ({0, 1} : Finset ℕ) := by
  have h0 : Cslib.Algorithms.SAT.Horn.derive
      (reduct positiveProgram.toStableModelInstance {0, 1}) ∅ = {0} := by
    ext x
    simp [positive_derive]
  have h1 : Cslib.Algorithms.SAT.Horn.derive
      (reduct positiveProgram.toStableModelInstance {0, 1}) {0} = {0, 1} := by
    ext x
    simp [positive_derive]
  have h2 : Cslib.Algorithms.SAT.Horn.derive
      (reduct positiveProgram.toStableModelInstance {0, 1}) {0, 1} = {0, 1} := by
    ext x
    simp [positive_derive]
  unfold IsStableModel
  rw [Cslib.Algorithms.SAT.Horn.close.eq_1, h0, ite_eq_right (by decide)]
  simp only [Finset.empty_union]
  rw [Cslib.Algorithms.SAT.Horn.close.eq_1, h1, ite_eq_right (by decide)]
  have hu : ({0} : Finset ℕ) ∪ {0, 1} = {0, 1} := by decide
  rw [hu, Cslib.Algorithms.SAT.Horn.close.eq_1, h2, ite_eq_left (by decide)]

example : Minimal positiveProgram.IsModel ({0, 1} : Set ℕ) := by
  simpa using isMinimalModel_of_isStableModel.1 positiveProgram {0, 1} positive_stable

end CSLibExtTest.Logic.StableModelsMinimal
