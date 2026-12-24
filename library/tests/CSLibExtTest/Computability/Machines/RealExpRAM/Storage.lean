/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.RealExpRAM.Storage
import Mathlib.Tactic.NormNum

/-!
# Tests for the memory words used by a run of the unit-cost real RAM

* A budget of $0$ instructions, `halt` and an instruction index outside the program use no word.
* `literal` uses its destination word only; a word used twice counts once.
* One `add` with three different words uses three words: the bound $3t$ of `card_usedWords_le` is
  attained for $t = 1$.
* `read` and `write` through a word holding a natural number use that word, the word it names and
  the other operand; through a word holding $-1$ they use that word only.
* `branchLE` uses its two compared words, and `exp` its operand and destination.
-/

namespace CSLibExtTest.Computability.RealExpRAM.Storage

open Cslib.Computability.RealExpRAM

-- A budget of `0` instructions uses no word, for every program, start and memory.
example (code : List Instruction) (pc : ℕ) (mem : ℕ → ℝ) : usedWords code 0 pc mem = ∅ := rfl

-- `halt` uses no word, for every budget and memory.
example (fuel : ℕ) (mem : ℕ → ℝ) : usedWords [.halt] fuel 0 mem = ∅ := by
  cases fuel <;> simp [usedWords]

-- An instruction index outside the program uses no word.
example (fuel : ℕ) (mem : ℕ → ℝ) : usedWords [.halt] (fuel + 1) 1 mem = ∅ := by
  simp [usedWords]

-- `literal 3 7` then `halt` uses word `3` only.
example (mem : ℕ → ℝ) : usedWords [.literal 3 7, .halt] 2 0 mem = {3} := by
  simp [usedWords]

-- Two additions on word `0` use word `0` once.
example (mem : ℕ → ℝ) : (usedWords [.add 0 0 0, .add 0 0 0, .halt] 3 0 mem).card = 1 := by
  simp [usedWords]

-- One addition with three different words uses `3 * 1` words, as many as `card_usedWords_le`
-- allows for a budget of one instruction.
example (mem : ℕ → ℝ) : (usedWords [.add 0 1 2] 1 0 mem).card = 3 * 1 := by
  simp [usedWords]

-- `read 0 5` with word `5` holding `9` uses words `5`, `9` and `0`.
example : usedWords [.read 0 5, .halt] 2 0 (fun i => if i = 5 then 9 else 0) = {5, 9, 0} := by
  norm_num [usedWords]

-- `write 5 1` with word `5` holding `9` uses words `5`, `1` and `9`.
example : usedWords [.write 5 1, .halt] 2 0 (fun i => if i = 5 then 9 else 0) = {5, 1, 9} := by
  norm_num [usedWords]

-- With every word holding `-1`, which is no natural number, `read 0 5` and `write 5 1` each use
-- word `5` only.
example : usedWords [.read 0 5, .halt] 2 0 (fun _ => -1) = {5} ∧
    usedWords [.write 5 1, .halt] 2 0 (fun _ => -1) = {5} := by
  rw [usedWords, usedWords]
  simp [Nat.floor_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]

-- `branchLE 1 2 1 1`, which continues at the `halt`, uses words `1` and `2`.
example (mem : ℕ → ℝ) : usedWords [.branchLE 1 2 1 1, .halt] 2 0 mem = {1, 2} := by
  simp [usedWords]

-- `exp 0 1` then `halt` uses words `1` and `0`.
example (mem : ℕ → ℝ) : usedWords [.exp 0 1, .halt] 2 0 mem = {1, 0} := by
  simp [usedWords]

end CSLibExtTest.Computability.RealExpRAM.Storage
