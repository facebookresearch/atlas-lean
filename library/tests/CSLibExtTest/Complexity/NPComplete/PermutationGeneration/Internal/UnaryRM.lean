/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.UnaryRM

/-!
Tests for `CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.UnaryRM`:
1. `uListToBin (rawTuple [0, 2, 3]) = bitEncode [0, 2, 3]`.
2. `uListsToBin (rawLists [[0, 2], [1]]) = bitEncode [[0, 2], [1]]`.
3. `unN` and `unM` extract `n` and `m` from `encodeE 3 [(0, 1)]`.
4. Single-step execution of a two-instruction program via `runs_addConst` and halting via
   `runs_halt`.
5. Type checks of `poly_uListToBin` and `poly_rmStep`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal.Test

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp

example : uListToBin (rawTuple [0, 2, 3]) = bitEncode ([0, 2, 3] : List ℕ) :=
  uListToBin_eq [0, 2, 3]

example : uListsToBin (rawLists [[0, 2], [1]]) = bitEncode ([[0, 2], [1]] : List (List ℕ)) :=
  uListsToBin_eq [[0, 2], [1]]

example : unN (encodeE 3 [(0, 1)]) = List.replicate 3 true :=
  unN_encodeE 3 [(0, 1)]

example : unM (encodeE 3 [(0, 1)]) = List.replicate 1 true :=
  unM_encodeE 3 [(0, 1)]

example (regs : Reg → List Bool) :
    Runs [.addConst rX1 2 1, .halt] 1 (mkState 0 regs [])
      (mkState 1 (Function.update regs rX1 (List.replicate 2 true ++ regs rX1)) []) :=
  runs_addConst (p := 0) (by decide) rfl regs []

example (regs : Reg → List Bool) :
    rmStep [.addConst rX1 2 1, .halt] (mkState 1 regs []) = mkState 1 regs [] :=
  runs_halt (p := 1) (by decide) rfl regs []

example : IsPolyTime uListToBin := poly_uListToBin

example (prog : List Instr) : IsPolyTime (rmStep prog) := poly_rmStep prog

end MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal.Test
