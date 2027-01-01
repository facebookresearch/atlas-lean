/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StringMatching.BlockTreeAccess
import all CSLibExt.Computability.Machines.WordRAM

/-! # Tests for random access in block trees -/

namespace Cslib.CombinatoricsOnWords.BlockTreeAccessTests

open Cslib.Computability.Machines.WordRAM

/-- The string `5 2 5 2` as a tree with one level: half the block length, the address of the
letters, four pointers, and the letters of the only two marked blocks. -/
private def tree : Fin 8 → BitVec 3 := ![1, 6, 0, 1, 0, 1, 5, 2]

private def query (i : BitVec 3) : ℕ → BitVec 3 := Function.update (fun _ ↦ 7) 0 i

-- One round of the loop takes ten instructions, in addition to four at the start and three at
-- the end. The other registers may hold anything at the start.
example : ((runExact blockTreeAccess 17 ⟨0, query 2, tree⟩).map fun s ↦ s.reg 0) = some 5 := by
  decide

example : ((runExact blockTreeAccess 17 ⟨0, query 3, tree⟩).map fun s ↦ s.reg 0) = some 2 := by
  decide

-- A tree without levels is the string itself behind a zero, and is read in seven instructions.
example : ((runExact blockTreeAccess 7 ⟨0, query 2, (![0, 5, 2, 6] : Fin 4 → BitVec 3)⟩).map
    fun s ↦ s.reg 0) = some 6 := by
  decide

-- A position behind the end of such a memory is not read as a letter.
example : runExact blockTreeAccess 7 ⟨0, query 3, (![0, 5, 2, 6] : Fin 4 → BitVec 3)⟩ = none := by
  decide

end Cslib.CombinatoricsOnWords.BlockTreeAccessTests
