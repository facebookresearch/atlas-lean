/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS is NP-complete

Source:
M. O. Albertson, G. G. Chappell, H. A. Kierstead, A. Kündgen and R. Ramamurthi, "Coloring with
no 2-colored `P₄`'s", Electronic Journal of Combinatorics 11(1) (2004), #R26,
doi:10.37236/1779 (Definition 2.1; Theorem 7.2).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartiteDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartite

/-!
# STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS is NP-complete

INSTANCE: a planar bipartite graph `G = (V, E)` (finite, simple, undirected).
QUESTION: does `G` have a star coloring with at most 3 colors, that is, a proper coloring with
3 colors in which no path on 4 vertices is 2-colored?

Albertson, Chappell, Kierstead, Kündgen and Ramamurthi, Definition 2.1: "An `r`-coloring of `G`
is called a star coloring if there are no 2-colored paths on 4 vertices" (their colorings are
proper, Section 1, and a 2-colored path is a subgraph, not necessarily induced, Section 2).
Theorem 7.2: "The problem of deciding if a planar bipartite graph has a star coloring with at
most 3 colors is NP-complete", by a reduction from PLANAR 3-COLORABILITY that replaces every
edge `uv` by a copy of `K_{2,3}` with `u`, `v` as its part of size 2.

A coloring with at most 3 colors is a proper coloring `C : G.Coloring (Fin 3)` (Mathlib's
`SimpleGraph.Coloring`). A path on 4 vertices is four distinct vertices `w, x, y, z` with `w ~ x`,
`x ~ y`, `y ~ z` (adjacency gives `w ≠ x`, `x ≠ y`, `y ≠ z`; the other three inequalities are
hypotheses). Consecutive vertices of the path get different colors, so the path uses only two
colors exactly when `C w = C y` and `C x = C z`; `IsStarColoring` forbids that. Bipartiteness
is Mathlib's `SimpleGraph.IsBipartite` (`Colorable 2`), and planarity is MathlibExt's
`SimpleGraph.IsPlanar`: a crossing-free straight-line drawing in the real plane, which by
Fáry's theorem exists exactly for the planar graphs.

The graph is given by an edge list on `Fin n`. Isolated vertices do not change the answer, so
the binary vertex count does not make the problem succinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted starThreeColorabilityPlanarBipartite_mem_NP :
    starThreeColorabilityPlanarBipartiteDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Albertson, Chappell, Kierstead, Kündgen and Ramamurthi
(2004), Theorem 7.2. -/
public theorem_wanted satDec_polyManyOneRed_starThreeColorabilityPlanarBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec starThreeColorabilityPlanarBipartiteDec

end MetaMathlibExt.Complexity.NPComplete.StarThreeColorabilityPlanarBipartite
