/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Circle graphs: definitions

The class of circle graphs, which the statements of
`WantedExt.Complexity.NPComplete.PathwidthCircleGraphsWanted` and
`WantedExt.Complexity.NPComplete.SimpleMaxCutCircleGraphsWanted` use, moved here unchanged so
that their proofs can import it.

A graph is a circle graph when it is isomorphic to the circle graph of a chord model in the sense
of `CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs`: chords `(a, b)` with `a < b`,
all endpoints distinct, two chords adjacent when their endpoints interleave
(`DominatingSetCircleGraph.circleGraph`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthCircleGraphs

/-- `G` is a circle graph: it is isomorphic to the circle graph of a chord model whose chords
`(a, b)` satisfy `a < b` and have pairwise distinct endpoints. -/
def IsCircleGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ C : List (ℕ × ℕ), (∀ c ∈ C, c.1 < c.2) ∧ (C.flatMap fun c => [c.1, c.2]).Nodup ∧
    Nonempty (G ≃g DominatingSetCircleGraph.circleGraph C)

end MetaMathlibExt.Complexity.NPComplete.PathwidthCircleGraphs
