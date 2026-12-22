/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BETWEENNESS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), BETWEENNESS; M. Opatrny,
"Total ordering problem" (1979).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BetweennessDefs
public import CSLibExt.Complexity.NPComplete.BetweennessMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Betweenness

/-!
# BETWEENNESS is NP-complete

A list of triples of distinct elements. The question is whether there is a total ordering in
which the middle element of every triple lies strictly between the other two.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `betweenness_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.BetweennessMemNP`.
-/

/-- **SAT reduces to BETWEENNESS.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), BETWEENNESS; M. Opatrny, "Total ordering problem" (1979). -/
public theorem_wanted satDec_polyManyOneRed_betweenness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec betweennessDec

end MetaMathlibExt.Complexity.NPComplete.Betweenness
