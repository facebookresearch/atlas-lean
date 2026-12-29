/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.AhoCorasickScanner

/-!
# Aho–Corasick scanner tests

The checks cover the three procedures on overlapping patterns, a pattern
that's a suffix of another, duplicate and empty patterns, an empty
dictionary and text, failure-link chains, and agreement with `stateSpec` and
`ReportsSpec` on the `ushers` example from the specification tests.
-/

@[expose] public section

set_option autoImplicit false

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Algorithms.Lean.StringMatching.AhoCorasick

/-- `he`, `she`, `his`, `hers`, with `h = 1`, `e = 2`, `s = 3`, `i = 4`,
`r = 5`, `u = 6`. -/
private abbrev pats : List (List Nat) := [[1, 2], [3, 1, 2], [1, 4, 3], [1, 2, 5, 3]]

/-- `ushers`. -/
private abbrev text : List Nat := [6, 3, 1, 2, 5, 3]

/-! ### The three procedures agree, and report the overlaps -/

example : search pats text = [([1, 2], 3), ([3, 1, 2], 3), ([1, 2, 5, 3], 5)] := by
  decide
example : searchStates pats text = search pats text := searchStates_eq pats text
example : searchFailure pats text = search pats text := searchFailure_eq pats text

/-- The AFP theory's executable example, with overlapping patterns. -/
example :
    searchStates [[0], [0,1], [1,0,1], [1,2], [1,2,0], [2], [2,0,0]]
        [0,1,2,2,0,1] =
      [([0], 0), ([0, 1], 1), ([1, 2], 2), ([2], 2), ([2], 3), ([0], 4),
        ([0, 1], 5)] := by
  decide

example :
    searchFailure [[0], [0,1], [1,0,1], [1,2], [1,2,0], [2], [2,0,0]]
        [0,1,2,2,0,1] =
      [([0], 0), ([0, 1], 1), ([1, 2], 2), ([2], 2), ([2], 3), ([0], 4),
        ([0, 1], 5)] := by
  rw [searchFailure_eq, ← searchStates_eq]
  decide

/-! ### States and failure links -/

example : state pats (text.take 1) = [] := by decide
example : state pats (text.take 4) = [3, 1, 2] := by decide
example : state pats (text.take 5) = [1, 2, 5] := by decide
example : state pats text = stateSpec pats text := state_eq_stateSpec pats text

/-- `she` fails to `he`, which fails to the empty state. -/
example : failure pats [3, 1, 2] = [1, 2] := by decide
example : failure pats [1, 2] = [] := by decide
example : failure pats [1, 2, 5, 3] = [3] := by decide

/-! ### Boundaries -/

example : search [] text = [] := by decide
example : search pats [] = [] := by decide
example : search [[], [1]] [1, 1] = [([1], 0), ([1], 1)] := by decide
example : search [[1, 2, 3]] [1, 2] = [] := by decide

/-- Duplicate patterns are reported once per dictionary entry. -/
example : search [[1], [1]] [1] = [([1], 0), ([1], 0)] := by decide

/-- A pattern occurring at every position, overlaps included. -/
example : search [[1, 1]] [1, 1, 1, 1] = [([1, 1], 1), ([1, 1], 2), ([1, 1], 3)] := by
  decide

/-! ### Agreement with the specification -/

example (i : Nat) (p : List Nat) :
    (p, i) ∈ searchFailure pats text ↔ ReportsSpec pats text i p :=
  searchFailure_correct_reportsSpec pats text i p

example : ReportsSpec pats text 3 [1, 2] := by
  rw [← searchFailure_correct_reportsSpec, searchFailure_eq]
  decide

example : ¬ ReportsSpec pats text 3 [1, 4, 3] := by
  rw [← searchFailure_correct_reportsSpec, searchFailure_eq]
  decide
