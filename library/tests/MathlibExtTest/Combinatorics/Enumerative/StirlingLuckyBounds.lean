/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyBounds
import MathlibExt.Combinatorics.Enumerative.StirlingLuckySetComputation

/-! # Tests for bounds from the first Stirling preference -/

open Finset MetaMathlibExt

private def shortWord : Fin 6 → ℕ := ![3, 3, 2, 2, 1, 1]
private def longWord : Fin 8 → ℕ := ![3, 3, 4, 4, 1, 2, 2, 1]

private theorem shortStirling : IsStirlingPermutation 3 shortWord := by
  apply IsStirlingPermutation.of_count_ofFn (by decide)
  · intro v hv
    obtain h | h | h : v = 1 ∨ v = 2 ∨ v = 3 := by have := mem_Icc.mp hv; omega
    all_goals subst v; decide
  · decide

private theorem longStirling : IsStirlingPermutation 4 longWord := by
  apply IsStirlingPermutation.of_count_ofFn (by decide)
  · intro v hv
    obtain h | h | h | h : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by have := mem_Icc.mp hv; omega
    all_goals subst v; decide
  · decide

-- The one-based assignment is 3,4,2,5,1,6; precisely 1,3,5 are lucky, so x = n = 3.
private theorem shortLucky : stirlingLuckySet (n := 3) shortWord = {1, 3, 5} :=
  (stirlingLuckySet_of_greedy_assignment shortStirling ![2, 3, 1, 4, 0, 5] {1, 3, 5}
    (by decide) (by decide)).1

-- Here x = 5 > n = 4. The assignment is 3,4,5,6,1,2,7,8, and spots 1,2,3 are lucky.
private theorem longLucky : stirlingLuckySet (n := 4) longWord = {1, 5, 6} :=
  (stirlingLuckySet_of_greedy_assignment longStirling ![2, 3, 4, 5, 0, 1, 6, 7] {1, 5, 6}
    (by decide) (by decide)).1

example : (stirlingLuckySet (n := 3) shortWord).card = shortWord 0 ∧
    3 ∈ stirlingLuckySet (n := 3) shortWord ∧
    ((stirlingLuckySet (n := 3) shortWord).filter (· < 3)).card = 1 ∧
    ∀ i : Fin 6, i.val + 1 ∈ stirlingLuckySet (n := 3) shortWord →
      stirlingParkSpot (n := 3) shortWord i ≤ shortWord 0 := by
  refine ⟨by rw [shortLucky]; decide, by rw [shortLucky]; decide,
    by rw [shortLucky]; decide, ?_⟩
  intro i hi
  rw [mem_stirlingLuckySet_iff.mp hi]
  exact (show ∀ j : Fin 6, shortWord j ≤ shortWord 0 by decide) i

example : (stirlingLuckySet (n := 4) longWord).card = longWord 0 ∧
    5 ∈ stirlingLuckySet (n := 4) longWord ∧
    ((stirlingLuckySet (n := 4) longWord).filter (· < 5)).card = 1 ∧
    ∀ i : Fin 8, i.val + 1 ∈ stirlingLuckySet (n := 4) longWord →
      stirlingParkSpot (n := 4) longWord i ≤ longWord 0 := by
  refine ⟨by rw [longLucky]; decide, by rw [longLucky]; decide,
    by rw [longLucky]; decide, ?_⟩
  intro i hi
  rw [mem_stirlingLuckySet_iff.mp hi]
  have h : ∀ j : Fin 8, j.val + 1 ∈ ({1, 5, 6} : Finset ℕ) → longWord j ≤ longWord 0 := by
    decide
  exact h i (longLucky ▸ hi)

example : (stirlingLuckySet (n := 4) longWord).card ≤ longWord 0 ∧
    ∀ i : Fin 8, i.val + 1 ∈ stirlingLuckySet (n := 4) longWord →
      stirlingParkSpot (n := 4) longWord i ≤ longWord 0 :=
  stirling_first_pref_ge_lucky 4 longWord longStirling (by rw [longLucky]; decide) 5
    (by rw [longLucky]; decide) (by rw [longLucky]; decide) (by decide) 0 (by decide)
