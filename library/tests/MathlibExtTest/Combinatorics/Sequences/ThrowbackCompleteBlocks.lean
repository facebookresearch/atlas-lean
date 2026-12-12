/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Sequences.ThrowbackCompleteBlocks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # Minimal complete blocks for the positive integers starting at three -/

open MetaMathlibExt MetaMathlibExt.ThrowbackBlocks

private abbrev X (i : ℕ) := i + 3
private lemma inc : StrictMono X := fun _ _ h => Nat.add_lt_add_right h 3

-- The example preceding Lemma 8 has two empty positions between 3 and 5.
private lemma entries (j : Fin 5) : partialPlacement X 2 ((11 : ℤ) + (j.val : ℤ)) =
    (![some 4, some 3, none, none, some 5] : Fin 5 → Option ℕ) j := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := 11), ← Nat.cast_add, placed inc]
  fin_cases j <;> decide +kernel

example : blockAt X 2 11 = [some 4, some 3, none, none, some 5] := by
  have full : complete X 2 11 5 := by
    intro i hi; interval_cases i
    · exact ⟨1, by decide, entries 1⟩
    · exact ⟨0, by decide, entries 0⟩
    · exact ⟨4, by decide, entries 4⟩
  have len : lengthAt X 2 11 = 5 := by
    apply le_antisymm (Nat.sInf_le (s := {L | complete X 2 11 L}) full)
    obtain ⟨t, ht, atFive⟩ := (Nat.sInf_mem (s := {L | complete X 2 11 L}) ⟨5, full⟩) 2 le_rfl
    by_contra! h
    have small : t ≤ 3 := by omega
    let j : Fin 5 := ⟨t, by omega⟩
    have eqn := (entries j).symm.trans atFive
    have last : ∀ u : Fin 5, (![some 4, some 3, none, none, some 5] : Fin 5 → Option ℕ) u =
        some 5 → u = 4 := by decide
    have e := congrArg Fin.val (last j eqn)
    change t = 4 at e; omega
  simp only [blockAt, map_cast, List.map_map, len]
  apply List.ext_getElem (by decide); intro t ht _
  have ht' : t < 5 := by simpa using ht
  have e := entries ⟨t, ht'⟩
  simp only [List.getElem_map, Function.comp_apply, List.getElem_range]
  refine e.trans ?_
  interval_cases t <;> rfl

-- The same three tracked values occupy different positions at times 8 and 11;
-- the exact characterization distinguishes their minimal blocks.
example : blockAt X 2 8 ≠ blockAt X 2 11 := by
  intro e
  have h := (partialPlacement_minimal_complete_blocks_iff_configurations X inc (by decide) 2).1
    8 11 |>.mp e
  have atEight : ((throwback id)^[8] X) 0 = X 0 := by decide +kernel
  have notAtEleven : ((throwback id)^[11] X) 0 ≠ X 0 := by decide +kernel
  exact notAtEleven ((h 0 (by decide) 0).mp atEight)

-- At stage zero the period is four. A block may therefore start three slots before zero.
example : blockAt X 0 (-3) = blockAt X 0 1 := by
  apply block_congr; intro t
  have h : (4 : ℤ) ∣ -3 + (t : ℤ) ↔ (4 : ℤ) ∣ 1 + (t : ℤ) := by omega
  change (if (4 : ℤ) ∣ -3 + (t : ℤ) then some 3 else none) =
    (if (4 : ℤ) ∣ 1 + (t : ℤ) then some 3 else none)
  simp only [h]
