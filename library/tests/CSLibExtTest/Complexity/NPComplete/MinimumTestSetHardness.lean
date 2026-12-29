/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumTestSetHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.Clique

/-! # Tests for the reduction from SAT to MINIMUM TEST SET -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumTestSetHardness

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.MinimumTestSet
open Cslib.Complexity.Karp Cslib.CookLevin

-- Missing header, truncated table, extra adjacency bit, and k larger than the graph.
example : reduce [] = bitEncode reject := by decide
example : reduce (encodeKG 1 2 []) = bitEncode reject := by decide
example : reduce (encodeKG 0 1 [false]) = bitEncode reject := by decide
example : reduce (encodeKG 1 0 []) = bitEncode reject := by decide

-- No edges leave just the element that belongs to no test.
example : reduce (encodeKG 0 0 []) = bitEncode ((1, [], 0) : MinimumTestSetInstance) := by
  decide

-- Edges (0,2) and (1,2) share one vertex. Its test is offered twice but needed only once.
example : reduce (encodeKG 1 3 [true, false, true]) =
    bitEncode ((5, [[0, 2], [1, 3], [0], [0, 1], [1], [0, 1]], 3) : MinimumTestSetInstance) := by
  decide

example : MinimumTestSetFeasible (target [(0, 2), (1, 2)] 1) := by
  apply tests_of_cover (S := {2}) (by decide)
  simp

example : ¬ MinimumTestSetFeasible (target [(0, 2), (1, 2)] 0) := by
  intro h
  obtain ⟨S, hs, hc⟩ := cover_of_tests h
  have he : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  have hfirst := hc (0, 2) (by simp)
  simp [he] at hfirst

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ x, decodeCNF x = none → minimumTestSetDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumTestSet
  exact ⟨f, hf, fun x hx => (h x).symm.trans
    (Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hx)⟩

end CSLibExtTest.Complexity.NPComplete.MinimumTestSetHardness
