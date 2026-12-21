/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacityMemNP

/-!
# Unit-capacity flow certificate tests

The table omits an isolated vertex, uses one edge backwards and has a shared sink.
The input uses the short, noncanonical spelling of the vertex count `4`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlow

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow
open MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity

private def routes : Inst := (4, [(0, 1, 1), (1, 2, 1)], (0, 1, 1), (2, 1, 1))

private def witness : Cert :=
  ([(0, 1), (1, 2)], [(0, ([], [1], []), ([], [], [])),
    (1, ([0], [], [0]), ([2], [], [0])), (2, ([], [], []), ([], [1], []))])

private theorem accepted : valid routes witness := by
  simp [valid, UnitWellFormed, WellFormed, endpoints, covered, neighbours, linked, balance,
    agrees, routes, witness]

-- A row that lists the same neighbour for both commodities violates joint capacity.
example : ¬valid routes (witness.1, (1, ([0], [], [0]), ([0], [], [0])) :: witness.2) := by
  intro h
  have hn := (h.2.2.2.2.2 _ List.mem_cons_self).2.1
  simp [neighbours] at hn

private def raw : List Bool := delimit [false, false] ++ bitEncode routes.2

private theorem raw_yes : unitCapacityDec raw = true := by
  have hx : bitDecode raw = some routes := by rfl
  simp only [unitCapacityDec, hx, decide_eq_true_eq]
  exact sound accepted

-- The NP witness works on noncanonical inputs and rejects the truncated initial frame.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w, List.length w ≤ p.eval raw.length ∧ V (raw, w) = true) ∧
    ∀ w, List.length w ≤ p.eval 1 → V ([true], w) = false := by
  obtain ⟨p, V, hv, h⟩ := undirectedTwoCommodityIntegralFlowUnitCapacity_mem_NP
  refine ⟨p, V, hv, (h raw).mp raw_yes, fun w hw => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro he
  have hy := (h [true]).mpr ⟨w, hw, he⟩
  have hn : bitDecode (α := Inst) [true] = none := by decide
  simp [unitCapacityDec, hn] at hy

end CSLibExtTest.Complexity.NPComplete.UnitFlow
