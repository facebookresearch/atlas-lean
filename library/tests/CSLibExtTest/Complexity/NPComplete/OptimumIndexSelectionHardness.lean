/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.OptimumIndexSelectionHardness

namespace MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection

open BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits)

example : Cslib.Complexity.PolyManyOneRed sat3Dec optimumIndexSelectionDec :=
  sat3Dec_polyManyOneRed_optimumIndexSelection

-- The two edge records agree on the distinguished attributes.
example : reduceVC (encodeKG 1 2 [true]) =
    bitEncode ((4, [[0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [2, 0, 0, 0], [2, 0, 1, 1]], 3) :
      OptimumIndexSelectionInstance) := by decide

private theorem oneEdge : edgesOfBits 2 [true] = [(0, 1)] := by decide

-- One endpoint in addition to the distinguished attributes is enough.
example : optimumIndexSelectionDec (reduceVC (encodeKG 1 2 [true])) = true := by
  classical
  rw [reduceVC_encodeKG _ _ _ (by decide), ite_eq_left (by decide : 1 ≤ 2),
    optimumIndexSelectionDec, bitDecode_bitEncode, decide_eq_true_eq, feasible_iff, oneEdge]
  refine ⟨instanceOf_wellFormed 2 1 _ (by simp), {0}, by simp, ?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨0, by simp, Or.inl rfl⟩

-- The distinguished attributes on their own cannot distinguish the edge records.
example : optimumIndexSelectionDec (reduceVC (encodeKG 0 2 [true])) = false := by
  classical
  rw [reduceVC_encodeKG _ _ _ (by decide), ite_eq_left (by decide : 0 ≤ 2),
    optimumIndexSelectionDec, bitDecode_bitEncode, Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
    feasible_iff, oneEdge]
  rintro ⟨_, s, hs, hc⟩
  have ht := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
  obtain ⟨j, hj, _⟩ := hc (0, 1) (by simp)
  simp [ht] at hj

-- The source rejects both a missing pair bit and a target size larger than the vertex count.
example : reduceVC (encodeKG 1 2 []) = [] := by decide
example : reduceVC (encodeKG 1 0 []) = [] := by decide

end MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection
