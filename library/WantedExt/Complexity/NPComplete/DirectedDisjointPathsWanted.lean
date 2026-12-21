/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DIRECTED DISJOINT PATHS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), DISJOINT PATHS; S.
Fortune, J. Hopcroft, and J. Wyllie, "The directed subgraph homeomorphism problem" (1980).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedDisjointPathsMemNP


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

/-!
# DIRECTED DISJOINT PATHS is NP-complete

A directed graph and a list of source-target pairs. The question is whether there are pairwise
vertex-disjoint directed paths joining each pair, with paths simple and endpoints matching the
pairs.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the hardness half of NP-completeness: a polynomial-time many-one reduction
from SAT (`Cslib.CookLevin.satDec`). The membership half, `directedDisjointPaths_mem_NP`, is
proved in `CSLibExt.Complexity.NPComplete.DirectedDisjointPathsMemNP`.
-/

/-- **SAT reduces to DIRECTED DISJOINT PATHS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), DISJOINT PATHS; S. Fortune, J. Hopcroft, and J. Wyllie, "The directed
subgraph homeomorphism problem" (1980). -/
public theorem_wanted satDec_polyManyOneRed_directedDisjointPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedDisjointPathsDec

end MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths
