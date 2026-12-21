/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShuffleSquare

/-! # Tests for UNSHUFFLING A SQUARE -/

open MetaMathlibExt.Complexity.NPComplete.ShuffleSquare MetaMathlibExt.BitstringEncoding

example : shuffleSquareDec ∈ Cslib.Complexity.NP := shuffleSquare_mem_NP

example : shuffleSquareDec [] = true := by
  have h : bitDecode (α := List ℕ) [] = some [] := rfl
  simp only [shuffleSquareDec, h, decide_eq_true_eq]
  exact ⟨trivial, [], .nil⟩

-- A dangling frame marker does not encode a word.
example : shuffleSquareDec [true] = false := by
  have h : bitDecode (α := List ℕ) [true] = none := rfl
  simp [shuffleSquareDec, h]

-- These different payloads decode to the same symbol.
example : shuffleSquareDec (delimit [false] ++ delimit [false, true]) = true := by
  have h : bitDecode (α := List ℕ) (delimit [false] ++ delimit [false, true]) = some [2, 2] := rfl
  simp only [shuffleSquareDec, h, decide_eq_true_eq]
  exact ⟨trivial, [2], .left 2 (.right 2 .nil)⟩

-- The two copies need not be contiguous.
example : ShuffleSquareFeasible [1, 1, 2, 2] :=
  ⟨[1, 2], .left 1 (.right 1 (.left 2 (.right 2 .nil)))⟩

example (a : ℕ) : ¬ ShuffleSquareFeasible [a] := by
  simp [ShuffleSquareFeasible, Cslib.Language.isShuffle_cons_iff,
    Cslib.Language.isShuffle_nil_iff]

#print axioms shuffleSquare_mem_NP
