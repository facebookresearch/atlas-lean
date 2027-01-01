/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognitionWeakRectangleVisibilityRecognitionMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Reduction
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# SAT reduces to RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS

INSTANCE: a graph `G = (V, E)`.
QUESTION: is `G` a weak rectangle visibility graph?

A graph is a weak rectangle visibility graph when its vertices can be given pairwise disjoint
closed axis-parallel rectangles such that any two adjacent vertices see each other along a band of
visibility. Rectangles of nonadjacent vertices may see each other as well, so these graphs are the
subgraphs of rectangle visibility graphs. The definitions, the encoding of instances and membership
in NP are in `WeakRectangleVisibilityRecognitionWeakRectangleVisibilityRecognitionMemNP`.

The proof of NP-hardness formalized here goes through colourings of the edges of a graph.

* `Guarded`: at least 53 copies of a finite bipartite graph without four-cycles, with four further
  vertices adjacent to one side of every copy, form a weak rectangle visibility graph exactly when
  the edges of the graph split into two caterpillar forests that satisfy a bound on degrees
  (`weak_of_admissible`, `admissible_of_weak`).
* `Gadgets`: a formula with clauses of at most three literals has such a graph, which can be split
  in this way exactly when the formula is satisfiable (`admissible_Bphi_iff`).
* `Reduction`: the resulting instance is computed in polynomial time.

Source: T. C. Shermer, "On rectangle visibility graphs III. External visibility and complexity", in
Proceedings of the 8th Canadian Conference on Computational Geometry (CCCG 1996), Carleton
University Press (1996), 234-239, doi:10.1515/9780773591134-041 (Section 1 for the definitions,
Section 4, Theorem 4.5, and Section 5 for NP-completeness). The rectangles are aligned with the
axes as in ISGCI, class gc_725.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

/-- **SAT reduces to RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Shermer (1996), Theorem 4.5 and Section 5. -/
public theorem satDec_polyManyOneRed_weakRectangleVisibilityRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec weakRectangleVisibilityRecognitionDec :=
  Cslib.Complexity.Karp.satDec_polyManyOneRed_sat3Dec.trans
    sat3Dec_polyManyOneRed_weakRectangleVisibilityRecognition

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
