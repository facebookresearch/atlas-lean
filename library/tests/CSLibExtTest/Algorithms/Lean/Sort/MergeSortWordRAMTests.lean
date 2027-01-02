/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sort.MergeSortWordRAM
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.IntervalCases

/-! # Tests for the word-RAM merge sort -/

namespace Cslib.Algorithms.Lean.MergeSortWordRAMTests

open Cslib.Computability.Machines.WordRAM

/-- Keys 9, 4, 9, 0 in cells 1 to 4 and pointers to them in cells 5 to 8. -/
private def start : Store where
  reg r := [0, 1, 4, 5, 9].getD r 0
  mem a := [0, 9, 4, 9, 0, 1, 2, 3, 4].getD a 0

/-! Four pointers are sorted by their keys within `57 * (4 * 3)` instructions. Equal keys are
allowed, and the least key moves to the front. -/

example : RunsWithin 5 32 wordRAMMergeSort start 684 fun σ =>
    σ.mem (σ.reg 3) = 4 ∧ σ.mem (σ.reg 3 + 1) = 2 ∧ (σ.reg 3 = 5 ∨ σ.reg 3 = 9) := by
  have hkeys : ∀ p ∈ [1, 2, 3, 4], p < 5 ∧ start.mem p < 2 ^ 5 := by decide
  have hcells : ∀ k p, [1, 2, 3, 4][k]? = some p → start.mem (5 + k) = p := by
    intro k p h
    have hk := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;> simpa [start] using h
  refine (wordRAMMergeSort_spec (w := 5) (S := 32) (σ := start) (l := [1, 2, 3, 4]) (a := 5)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl hcells hkeys).mono (by decide)
      fun σ ⟨l, hperm, hsorted, hget, hstart, _⟩ => ?_
  have hmem := List.mem_permutations'.mpr hperm
  have hall : ∀ l ∈ [1, 2, 3, 4].permutations', l.Pairwise (fun p q => start.mem p ≤ start.mem q) →
      l[0]? = some 4 ∧ l[1]? = some 2 := by decide
  obtain ⟨h₀, h₁⟩ := hall l hmem hsorted
  exact ⟨hget 0 _ h₀, hget 1 _ h₁, hstart⟩

/-! A single pointer needs no pass. -/

example : RunsWithin 4 16 wordRAMMergeSort
    { reg := fun r => [0, 1, 1, 2, 3].getD r 0, mem := fun a => [0, 7, 1].getD a 0 } 57
      fun σ => σ.mem (σ.reg 3) = 1 := by
  refine (wordRAMMergeSort_spec (w := 4) (S := 16) (l := [1]) (a := 2)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
    (fun k p h => by
      have hk := (List.getElem?_eq_some_iff.mp h).1
      obtain rfl : k = 0 := by simpa using hk
      simpa using h) (by decide)).mono (by decide) fun σ ⟨l, hperm, _, hget, _⟩ => ?_
  obtain rfl := List.perm_singleton.mp hperm
  exact hget 0 1 rfl

end Cslib.Algorithms.Lean.MergeSortWordRAMTests
