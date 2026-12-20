/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.OccurrenceCountResidues

/-! # Tests for the contiguous-occurrence counter -/

open Cslib.Algorithms.Lean.StringMatching Cslib.Language
open scoped Computability

-- Adjacent starts share two letters. Discarding a completed match would lose the second start.
example : occurrences ['a', 'a', 'a'] ['a', 'a', 'a', 'a'] = [0, 1] := by decide

example : ['a', 'a', 'a', 'a'] ∈ (occurrenceCountDFA ['a', 'a', 'a'] (2 : ZMod 3)).accepts := by
  change ((occurrenceCountDFA _ _).eval _).2 = (2 : ZMod 3)
  decide

-- The same symbols with a gap give zero contiguous hits, although the subsequence exists.
example : ((occurrenceCountDFA [8, 3, 8] (0 : ZMod 2)).eval [8, 5, 3, 8]).2 = 0 := by decide

-- Overlapping hits with a nonconstant pattern: the first and third copies share no letter,
-- but the middle copy intersects each of them. The residue modulo two is one, not zero.
example : [4, 6, 4, 6, 4, 6, 4] ∉ (occurrenceCountDFA [4, 6, 4] (0 : ZMod 2)).accepts := by
  change ¬ ((occurrenceCountDFA _ _).eval _).2 = (0 : ZMod 2)
  decide

-- With an empty pattern, a two-letter input has three boundaries, not one empty embedding.
example : occurrences ([] : List ℕ) [9, 2] = [0, 1, 2] := by decide
example : ((occurrenceCountDFA ([] : List ℕ) (3 : ZMod 5)).eval [9, 2]).2 = 3 := by decide

-- Modulus one accepts every word, even over an infinite alphabet.
example (u w : List ℕ) : w ∈ (occurrenceCountDFA u (0 : ZMod 1)).accepts := by
  change ((occurrenceCountDFA u (0 : ZMod 1)).eval w).2 = 0
  exact Subsingleton.elim _ _

example : Language.IsRegular {w : List (Fin 2) | Even (occurrences [0, 1, 1, 0] w).length} :=
  isRegular_evenBinaryOccurrenceCounts.1
