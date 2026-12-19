/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.SubsequenceCountResidues

/-! # Tests for counting subsequence embeddings modulo a positive integer -/

open Cslib.Language
open scoped Computability

-- Even over the empty alphabet, the empty word embeds in the empty input exactly once.
example : ([] : List (Fin 0)) ∈ (subsequenceCountDFA [] (1 : ZMod 3)).accepts := by
  rw [accepts_subsequenceCountDFA]
  rfl

-- The empty pattern still has one embedding after scanning a nonempty word.
example : (subsequenceCountDFA ([] : List ℕ) (0 : ZMod 3)).eval [8, 8, 5] 0 = 1 := by
  decide

-- Four equal positions give six pairs, not one distinct word and not sixteen ordered pairs.
example : (([7, 9, 7, 7, 7] : List ℕ).sublists.count [7, 7]) = 6 := by decide
example : (subsequenceCountDFA [7, 7] (1 : ZMod 5)).eval [7, 9, 7, 7, 7] (Fin.last 2) = 1 := by
  decide

-- One input position cannot fill both equal pattern positions.
example : (subsequenceCountDFA [4, 4] (0 : ZMod 3)).eval [4] (Fin.last 2) = 0 := by decide

-- Modulo one the only residue is accepted for every pattern and input.
example {α : Type*} [DecidableEq α] (u w : List α) :
    w ∈ (subsequenceCountDFA u (0 : ZMod 1)).accepts := by
  rw [accepts_subsequenceCountDFA]
  exact Subsingleton.elim _ _

-- There is no contiguous 0110 in either word. The first has one gapped embedding;
-- a second possible final zero gives two in the next word.
private def parityDFA := subsequenceCountDFA ([0, 1, 1, 0] : List (Fin 2)) (0 : ZMod 2)

example : [0, 1, 0, 1, 0] ∉ parityDFA.accepts := by
  change ¬ parityDFA.eval _ (Fin.last 4) = 0
  decide

example : [0, 1, 0, 1, 0, 0] ∈ parityDFA.accepts := by
  change parityDFA.eval _ (Fin.last 4) = 0
  decide

example : Language.IsRegular {w : List (Fin 2) | Even (w.sublists.count [0, 1, 1, 0])} :=
  isRegular_evenSubsequenceCount0110
