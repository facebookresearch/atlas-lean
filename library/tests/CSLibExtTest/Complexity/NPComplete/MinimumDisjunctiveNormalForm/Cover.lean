/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Cover

/-! Tests for covering a pair and for repeated supports with distinct tags. -/

open MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm Cover

example : row 3 {0, 2, 3} = [true, false, true] := by decide

example : table 1 1 [∅, ∅] = (3, [[true, false, false], [false, false, false],
    [false, true, false], [false, false, false], [false, false, true]], 3) := by decide

-- With both the empty and doubleton supports allowed, one box covers both singletons.
example : MinimumDisjunctiveNormalFormFeasible (table 2 1 [∅, {0, 1}]) := by
  apply feasible_of_cover _ (fun _ => {0, 1})
  · intro i _
    decide
  · intro i _ s hs
    rcases Finset.subset_insert_iff.mp hs |> Finset.subset_singleton_iff.mp with h | h
    · by_cases h₀ : 0 ∈ s
      · rw [← Finset.insert_erase h₀, h]; simp
      · rw [Finset.erase_eq_of_notMem h₀] at h; simp [h]
    · by_cases h₀ : 0 ∈ s
      · rw [← Finset.insert_erase h₀, h]; simp
      · rw [Finset.erase_eq_of_notMem h₀] at h; simp [h]
  · intro x hx
    exact ⟨0, by decide, by simp; omega⟩
  · intro s hs
    simp at hs
    rcases hs with rfl | rfl <;> decide

-- Without the doubleton, no saving is possible, even when the empty support occurs twice.
example : ¬ MinimumDisjunctiveNormalFormFeasible (table 2 1 [∅, ∅]) := by
  intro h
  obtain ⟨B, hm, hc⟩ := cover_of_feasible (by decide) (by simp) (by simp) (by simp) h
  obtain ⟨h₀, hcard | he⟩ := hm 0 (by decide)
  · obtain ⟨i, hi, h₁⟩ := hc 1 (by decide)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    rw [show i = 0 by omega, hx, Finset.mem_singleton] at h₁
    rw [hx, Finset.mem_singleton] at h₀
    omega
  · simp at he
    simp [he] at h₀
