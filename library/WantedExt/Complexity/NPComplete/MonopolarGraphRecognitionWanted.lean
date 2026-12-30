/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SAT reduction to MONOPOLAR GRAPH RECOGNITION

Source:
A. Farrugia, "Vertex-partitioning into fixed additive induced-hereditary properties is
NP-hard", Electronic Journal of Combinatorics 11 (2004), #R46, doi:10.37236/1799
(arXiv:math/0306158; Theorem 2);
ISGCI (https://www.graphclasses.org/classes/gc_1272.html), class monopolar, problem
"Recognition": NP-complete, citing Farrugia.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition

/-!
# SAT reduction to MONOPOLAR GRAPH RECOGNITION

INSTANCE: a graph `G = (V, E)`. QUESTION: is `G` monopolar, i.e., can `V` be partitioned into
sets `A` and `B` such that `G[A]` is edgeless and every connected component of `G[B]` is a
complete graph?

The graph is simple and given by an edge list on `Fin n`. Either part may be empty.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in NP is proved by `monopolarGraphRecognition_mem_NP` in
`CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionMemNP`.
The remaining target is a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to MONOPOLAR GRAPH RECOGNITION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Farrugia (2004), Theorem 2; ISGCI, class `gc_1272`. -/
public theorem_wanted satDec_polyManyOneRed_monopolarGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec monopolarGraphRecognitionDec

end MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition
