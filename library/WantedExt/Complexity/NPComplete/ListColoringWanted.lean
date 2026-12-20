/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LIST COLORING is NP-complete

Source:
J. Kratochvíl and Z. Tuza, "Algorithmic complexity of list colorings", Discrete Applied
Mathematics, 1994.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ListColoringMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ListColoring

/-!
# LIST COLORING is NP-complete

An undirected graph with an explicit finite color list for every vertex. The question is
whether there is a proper coloring choosing each vertex's color from its own list.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

`listColoring_mem_NP` proves membership in `Cslib.Complexity.NP`. The other half of
NP-completeness is the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from 3-COLOR (`Cslib.Complexity.Karp.col3Dec`) stated below.
-/

/-- **3-COLOR reduces to LIST COLORING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: J. Kratochvíl and Z. Tuza, "Algorithmic complexity of list
colorings", Discrete Applied Mathematics, 1994. -/
public theorem_wanted col3Dec_polyManyOneRed_listColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.col3Dec listColoringDec

end MetaMathlibExt.Complexity.NPComplete.ListColoring
