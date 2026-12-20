/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LONGEST CYCLE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), LONGEST CYCLE.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LongestCycleDefs
public import CSLibExt.Complexity.NPComplete.LongestCycleMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCycle

/-!
# LONGEST CYCLE is NP-complete

An undirected graph and a bound `K`. The question is whether the graph has a simple cycle with
at least `K` edges (and at least three vertices).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `longestCycle_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.LongestCycleMemNP`.
-/

/-- **SAT reduces to LONGEST CYCLE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), LONGEST CYCLE. -/
public theorem_wanted satDec_polyManyOneRed_longestCycle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec longestCycleDec

end MetaMathlibExt.Complexity.NPComplete.LongestCycle
