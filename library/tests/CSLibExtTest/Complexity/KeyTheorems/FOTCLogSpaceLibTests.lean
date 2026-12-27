/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.LogSpaceLib

namespace Cslib.Complexity.FOTC.Internal

open _root_.Turing
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- Carry-chain and LSB-to-MSB comparison helpers on concrete binary values.
example : carryAt 7 3 = true := by decide
example : carryAt 5 3 = false := by decide
example : (7 + 1).testBit 3 = xor ((7 : ℕ).testBit 3) (carryAt 7 3) := testBit_add_one 7 3
example : ltScan 5 6 4 = true := by decide
example : ltScan 6 5 4 = false := by decide
example : ltScan 5 5 4 = false := by decide

-- `parseNOutcome` decodes delimited numbers (`encodeNat 0`, `encodeNat 5`, non-canonical `[false]`)
-- and rejects malformed prefixes or oversized bitstrings.
example : parseNOutcome (bitEncode ((5 : ℕ), [true])) 1 (bitEncode ((5 : ℕ), [true])).length.size =
    some (⟨8, by decide⟩, ⟨5, by decide⟩) := by decide

example : parseNOutcome (delimit [] ++ bitEncode ([] : List Bool)) 1 1 =
    some (⟨2, by decide⟩, ⟨0, by decide⟩) := by decide

example : parseNOutcome (delimit [false] ++ [true, false, false, false]) 1 3 =
    some (⟨4, by decide⟩, ⟨2, by decide⟩) := by decide

example : parseNOutcome [true, true] 1 2 = none := by decide
example : parseNOutcome [false] 0 1 = none := by decide

-- Space bound `compile_runsInSpace` and empty-input rejection `detPath_init_empty`.
private def acceptOnFirstTrueProg : RegProg 2 (Fin 3) where
  start := 0
  inst
    | ⟨0, _⟩ => .inBranch 2 2 1
    | ⟨1, _⟩ => .accept
    | ⟨2, _⟩ => .reject

example (x : List Bool) :
    (compile (by omega : 0 < 2) acceptOnFirstTrueProg).RunsInSpace x
      (2 * 2 * Nat.log 2 (x.length + 1) + 3 * 2) :=
  compile_runsInSpace (by omega) acceptOnFirstTrueProg x

example : RegAccepts acceptOnFirstTrueProg [true, false] := by
  refine ⟨by decide, ⟨1, 1, fun _ => ⟨0, by decide⟩⟩, ?_, rfl⟩
  exact Relation.ReflTransGen.single
    (RegStep.inBranchTrue (c := regInitCfg acceptOnFirstTrueProg [true, false]) rfl (by decide))

example : ¬ RegAccepts acceptOnFirstTrueProg [] := fun h => h.1 rfl

example : ∃ c', DetPath (compile (by omega : 0 < 2) acceptOnFirstTrueProg) [] 1
      ((compile (by omega : 0 < 2) acceptOnFirstTrueProg).initCfg []) c' ∧
    c'.Halted ∧ c'.output = [] :=
  detPath_init_empty (by omega) acceptOnFirstTrueProg

end Cslib.Complexity.FOTC.Internal
