/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ISOMORPHIC SPANNING TREE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND8] ISOMORPHIC SPANNING TREE
(transformation from HAMILTONIAN PATH, the case where `T` is a path);
C. H. Papadimitriou and M. Yannakakis, "The complexity of restricted spanning tree problems",
Journal of the ACM 29(2) (1982), 285-309, doi:10.1145/322307.322309.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree

/-!
# ISOMORPHIC SPANNING TREE is NP-complete

An instance is a graph `G = (V, E)` and a tree `T = (V_T, E_T)`. The question is whether `G`
contains a spanning tree isomorphic to `T`, i.e. a subgraph of `G` on all of `V` that is a tree
and is isomorphic to `T`. When `T` is a path this is HAMILTONIAN PATH; Papadimitriou and
Yannakakis (1982) show that it stays NP-complete for other tree families, e.g. full binary
trees.

Both graphs are simple and given by edge lists: `G` on `Fin n`, `T` on `Fin m`. Nothing forces
`m = n`; when they differ no spanning tree of `G` is isomorphic to `T`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **ISOMORPHIC SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted isomorphicSpanningTree_mem_NP :
    isomorphicSpanningTreeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to ISOMORPHIC SPANNING TREE.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND8]; Papadimitriou and
Yannakakis (1982). -/
public theorem_wanted satDec_polyManyOneRed_isomorphicSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec isomorphicSpanningTreeDec

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree
