/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ChromaticIndex

@[expose] public section

open MathlibExt.GraphTheory.ChromaticIndexWanted

namespace MathlibExtTest.GraphTheory.ChromaticIndex

/-- The multigraph on one vertex with no edges. -/
def noEdges : SimpleGraph.EdgeIndexedMultigraph Unit Empty :=
  ⟨Empty.elim, fun e => e.elim⟩

/-- With no edges the chromatic index is `0`. -/
theorem chromaticIndex_noEdges : chromaticIndex noEdges = 0 :=
  ((chromaticIndex_spec noEdges).2.2).2 inferInstance

/-- Two parallel edges between the two vertices of `Bool`. -/
def twoParallel : SimpleGraph.EdgeIndexedMultigraph Bool Bool :=
  ⟨fun _ => s(false, true), fun _ v h => by cases v <;> simp_all⟩

/-- Two parallel edges are coloured properly by two colours, so their chromatic index is at most
`2`, and it is not `0` since there are edges. -/
theorem chromaticIndex_twoParallel : chromaticIndex twoParallel ≤ 2 ∧
    chromaticIndex twoParallel ≠ 0 := by
  refine ⟨((chromaticIndex_spec twoParallel).1 2).2
    ⟨fun e => if e then 1 else 0, fun e f hne _ => by cases e <;> cases f <;> simp_all⟩, ?_⟩
  rw [Ne, (chromaticIndex_spec twoParallel).2.2]
  exact fun h => h.elim true

end MathlibExtTest.GraphTheory.ChromaticIndex
