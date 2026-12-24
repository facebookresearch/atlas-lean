/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# 2-subdivision graphs

The edge list of the 2-subdivision of a graph given by an edge list (`twoSubdivisionEdges`), and
the class of graphs isomorphic to such a 2-subdivision (`IsTwoSubdivision`). The definitions are
used by `WantedExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanarWanted`,
the wanted modules on 2-subdivision graphs built on it, and
`CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar

/-- The edges of the 2-subdivision of the graph on `0, ..., m - 1` with edge list `es`: the
`j`-th edge `(a, b)` becomes the path `a - (m + 2j) - (m + 2j + 1) - b` through two new
vertices. -/
def twoSubdivisionEdges (m : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.flatMap fun (e, j) =>
    [(e.1, m + 2 * j), (m + 2 * j, m + 2 * j + 1), (m + 2 * j + 1, e.2)]

/-- `G` is a 2-subdivision: it is isomorphic to the 2-subdivision of a simple graph on
`0, ..., m - 1` with a simple edge list `es` (no duplicate edges in either orientation, no
self-loops, endpoints in range). -/
def IsTwoSubdivision {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (m : ℕ) (es : List (ℕ × ℕ)),
    (es.Nodup ∧ ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) ∧
      Nonempty (G ≃g Cslib.Complexity.Karp.edgeGraph (m + 2 * es.length)
        (twoSubdivisionEdges m es))

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar

end
