/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TriangleFreeIndependentSetIndSetDecPolyManyOneRedTriangleFreeIndependentSet

import Mathlib.Data.Finset.Powerset

/-! # Tests of triangle-free independent-set instances -/

namespace CSLibExtTest.Complexity.NPComplete
namespace TriangleFreeIndependentSetIndSetDecPolyManyOneRedTriangleFreeIndependentSet

open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

private def pathInstance : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 2)

example : TriangleFreeIndependentSetFeasible pathInstance := by
  change TriangleFreeIndependentSetFeasible (4, [(0, 1), (1, 2), (2, 3)], 2)
  refine ⟨{0, 2}, by decide, ?_⟩
  simp only [SimpleGraph.isIndepSet_iff, Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj]
  decide

example : ¬ TriangleFreeIndependentSetFeasible (4, [(0, 1), (1, 2), (2, 3)], 3) := by
  simp only [TriangleFreeIndependentSetFeasible, Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.isIndepSet_iff, SimpleGraph.fromRel_adj]
  decide

example : ¬ WellFormed (4, [(0, 1), (1, 2), (2, 3)], 0) := by
  simp [WellFormed]

example : ¬ WellFormed (4, [(0, 1), (1, 2), (0, 2)], 2) := by
  intro h
  apply h.2.1 {0, 1, 2}
  simp [SimpleGraph.is3Clique_triple_iff, Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj]

example : triangleFreeIndependentSetDec [] = false := rfl

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, Cslib.Complexity.Karp.indSetDec x = true →
      triangleFreeIndependentSetDec (f x) = true) ∧
    (∀ x, Cslib.Complexity.Karp.indSetDec x = false →
      triangleFreeIndependentSetDec (f x) = false) := by
  obtain ⟨f, hf, h⟩ := indSetDec_polyManyOneRed_triangleFreeIndependentSet
  exact ⟨f, hf, fun x hx => (h x).symm.trans hx, fun x hx => (h x).symm.trans hx⟩

end TriangleFreeIndependentSetIndSetDecPolyManyOneRedTriangleFreeIndependentSet
end CSLibExtTest.Complexity.NPComplete
