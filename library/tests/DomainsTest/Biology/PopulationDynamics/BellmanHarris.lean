/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.BellmanHarris

open BellmanHarris SevastyanovTree

-- A newborn founder contributes one to size but nothing to total generation.
example (ω : Marks) (U : List ℕ → unitInterval) (p : ℝ) :
    population ω 0 = 1 ∧ totalGeneration ω 0 = 0 ∧ labelledPopulation ω U p 0 = 1 := by
  have hbirth (u : List ℕ) : 0 ≤ birth ω u := by
    induction u with
    | nil => exact le_rfl
    | cons i u ih => exact add_nonneg ih (ω u).1.property.le
  have halive : edges ω 0 .pendant = {[]} := by
    ext u
    cases u with
    | nil =>
      simp [edges, occurs, birth, death]
      exact (ω []).1.property
    | cons i u =>
      have h : 0 < birth ω (i :: u) := add_pos_of_nonneg_of_pos (hbirth u) (ω u).1.property
      simp [edges, h.not_ge]
  have hlabel : {u ∈ edges ω 0 .pendant | RetainsLabel U p u} = {[]} := by
    rw [halive]
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨And.left, by rintro rfl; exact ⟨rfl, trivial⟩⟩
  rw [labelledPopulation, hlabel]
  simp [population, totalGeneration, halive]

-- A child and a grandchild on distinct lines can be alive together.
example {ω : Marks} {t : ℝ} (h : edges ω t .pendant = {[0], [0, 1]}) :
    population ω t = 2 ∧ totalGeneration ω t = 3 := by
  have hne : [0] ≠ ([0, 1] : List ℕ) := by decide
  rw [population, totalGeneration, h, Set.ncard_pair hne, finsum_mem_pair hne]
  norm_num

-- The child's good mark cannot reverse loss in its parent. Equality at the threshold
-- on the other branch retains the label.
example {ω : Marks} {t p : ℝ} (U : List ℕ → unitInterval)
    (h : edges ω t .pendant = {[0], [0, 1]}) (hkeep : (U [0] : ℝ) = p)
    (hloss : (U [1] : ℝ) < p) : labelledPopulation ω U p t = 1 := by
  have hs : {u ∈ edges ω t .pendant | RetainsLabel U p u} = {[0]} := by
    rw [h]
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu | rfl, hU⟩
      · exact hu
      · exact (hloss.not_ge hU.1.2).elim
    · rintro rfl
      exact ⟨Or.inl rfl, trivial, hkeep.ge⟩
  simp [labelledPopulation, hs]

-- Extinction leaves both aggregates zero.
example {ω : Marks} {t : ℝ} (h : edges ω t .pendant = ∅) :
    population ω t = 0 ∧ totalGeneration ω t = 0 := by
  simp [population, totalGeneration, h]
