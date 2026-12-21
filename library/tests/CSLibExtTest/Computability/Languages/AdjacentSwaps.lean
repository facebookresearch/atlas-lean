/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.AdjacentSwaps

/-! # Boundary cases for the two adjacent-swap operations -/

open Cslib.Language

example : ([] : List Bool).swapPairs = [] := rfl
example : [true].swapPairs = [true] := rfl

-- Two complete pairs move, while the odd tail stays put.
example : [1, 0, 3, 2, 4] ∈ List.swapPairs '' ({[0, 1, 2, 3, 4]} : Language ℕ) :=
  ⟨_, rfl, rfl⟩

-- Neither an empty input nor a singleton input has a pair to choose.
example (w : List Bool) : w ∉ oneSwap ({[]} : Language Bool) := by
  rintro ⟨u, rfl, i, _⟩
  exact Fin.elim0 i

example (w : List Bool) : w ∉ oneSwap ({[true]} : Language Bool) := by
  rintro ⟨u, rfl, i, _⟩
  exact Fin.elim0 i

-- The chosen letters can straddle a boundary between disjoint pairs.
example : [0, 2, 1, 3] ∈ oneSwap ({[0, 1, 2, 3]} : Language ℕ) :=
  ⟨_, rfl, ⟨1, by decide⟩, rfl⟩

-- Equal letters may be swapped. Unequal letters may not simply be left alone.
example : [true, true] ∈ oneSwap ({[true, true]} : Language Bool) :=
  ⟨_, rfl, ⟨0, by decide⟩, rfl⟩

example : [false, true] ∉ oneSwap ({[false, true]} : Language Bool) := by
  rintro ⟨u, rfl, i, hi⟩
  exact (by decide : ¬ ∃ j : Fin 1, [false, true].swap j (j.val + 1) = [false, true]) ⟨i, hi⟩

-- Reversing three distinct letters is a permutation, but not one adjacent swap.
example : [2, 1, 0] ∉ oneSwap ({[0, 1, 2]} : Language ℕ) := by
  rintro ⟨u, rfl, i, hi⟩
  exact (by decide : ¬ ∃ j : Fin 2, [0, 1, 2].swap j (j.val + 1) = [2, 1, 0]) ⟨i, hi⟩
