/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.UnmarkedFactorPigeonhole
import Mathlib.Data.List.Sublists

/-!
# Tests for long factors avoiding marked letters

The marked letters of a Boolean word are its `false` letters (`p = id`).
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Words.UnmarkedFactorPigeonhole

/-- The word `1 1 0 1 1`: one marked letter in the middle of five letters. -/
def evenWord : List Bool := [true, true, false, true, true]

/-- The word `0 1 1 1 1`: the same marked letter placed at the start. -/
def clusteredWord : List Bool := [false, true, true, true, true]

/-- `evenWord` has one marked letter. -/
example : evenWord.countP (fun a => !id a) = 1 := by decide

/-- With at most one marked letter, the bound `5 ≤ 1 + 2 |u|` gives an unmarked factor of
length at least `2`. -/
example : ∃ u, u <:+: evenWord ∧ (∀ a ∈ u, id a = true) ∧ 2 ≤ u.length := by
  obtain ⟨u, hu, hg, hl⟩ :=
    List.exists_infix_forall_length_le_of_countP_le (w := evenWord) (k := 1) id (by decide)
  exact ⟨u, hu, hg, by simp only [evenWord, List.length_cons, List.length_nil] at hl; omega⟩

/-- The bound is attained when the marked letter splits the word evenly: `evenWord` has no
unmarked factor of length `3`. -/
example : ¬ ∃ u, u <:+: evenWord ∧ (∀ a ∈ u, id a = true) ∧ 3 ≤ u.length := by
  rintro ⟨u, hu, hg, hl⟩
  have key : ∀ v ∈ evenWord.sublists, v <:+: evenWord → (∀ a ∈ v, id a = true) →
      v.length < 3 := by decide
  exact absurd hl (Nat.not_le.mpr (key u (List.mem_sublists.mpr hu.sublist) hu hg))

/-- Placing the marked letter at the start leaves a longer unmarked factor: `clusteredWord` has
the unmarked factor `1 1 1 1` of length `4`. -/
example : ∃ u, u <:+: clusteredWord ∧ (∀ a ∈ u, id a = true) ∧ 4 ≤ u.length :=
  ⟨[true, true, true, true], by decide, by decide, by decide⟩

/-- A word without marked letters: the exact-count form gives `|w| ≤ 0 + 1 · |u|`, so the
unmarked factor is the whole word. -/
example : ∃ u, u <:+: [true, true, true] ∧ (∀ a ∈ u, id a = true) ∧ 3 ≤ u.length := by
  obtain ⟨u, hu, hg, hl⟩ := List.exists_infix_forall_length_le_countP id [true, true, true]
  exact ⟨u, hu, hg, by simpa using hl⟩

/-- A word of marked letters only: the exact-count form `3 ≤ 3 + 4 |u|` holds with the empty
factor, which is the only unmarked factor. -/
example : ∀ u, u <:+: [false, false, false] → (∀ a ∈ u, id a = true) → u = [] := by
  intro u hu hg
  have key : ∀ v ∈ [false, false, false].sublists, (∀ a ∈ v, id a = true) → v = [] := by
    decide
  exact key u (List.mem_sublists.mpr hu.sublist) hg

end MathlibExtTest.Combinatorics.Words.UnmarkedFactorPigeonhole
