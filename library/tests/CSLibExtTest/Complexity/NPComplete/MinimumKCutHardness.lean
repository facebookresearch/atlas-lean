/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumKCutHardness

/-! # Tests for SAT to MINIMUM k-CUT -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumKCutHardness

open MetaMathlibExt.Complexity.NPComplete.MinimumKCut
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec minimumKCutDec :=
  satDec_polyManyOneRed_minimumKCut

-- The isolate supplies the second part even when the whole graph is the clique.
example : reduce (encodeKG 2 2 [true]) =
    bitEncode ((3, [(0, 1, 1)], 2, 0) : MinimumKCutInstance) := by
  rw [reduce, cliqueToDensest, decodeKG_encodeKG]
  simp only [show [true].length = (pairs 2).length by decide, ite_true, convert_eq]
  decide

-- With all three edges available, grouping two vertices saves one and allows two cuts.
example : reduce (encodeKG 2 3 [true, true, true]) =
    bitEncode ((4, [(0, 2, 1), (0, 1, 1), (1, 2, 1)], 3, 2) : MinimumKCutInstance) := by
  rw [reduce, cliqueToDensest, decodeKG_encodeKG]
  simp only [show [true, true, true].length = (pairs 3).length by decide, ite_true, convert_eq]
  decide

-- A deficit of edges must reject rather than round the cut bound up to zero.
example : reduce (encodeKG 2 2 [false]) = [] := by
  rw [reduce, cliqueToDensest, decodeKG_encodeKG]
  simp only [show [false].length = (pairs 2).length by decide, ite_true, convert_eq]
  decide

-- The empty clique is valid even on no vertices, unlike a missing adjacency bit.
example : reduce (encodeKG 0 0 []) = bitEncode ((2, [], 2, 0) : MinimumKCutInstance) := by
  rw [reduce, cliqueToDensest, decodeKG_encodeKG]
  simp only [show ([] : List Bool).length = (pairs 0).length by decide, ite_true, convert_eq]

example : reduce (encodeKG 0 2 []) = [] := by decide

-- The fixed CLIQUE no-instance used for undecodable SAT input stays negative.
example : minimumKCutDec (reduce noKG) = false := by rw [← reduce_correct, cliqueDec_noKG]

end CSLibExtTest.Complexity.NPComplete.MinimumKCutHardness
