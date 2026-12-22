/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 1-IN-3-SAT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), ONE-IN-THREE 3-SAT; T. J. Schaefer, "The complexity of satisfiability
problems" (1978).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OneInThreeSatDefs
public import CSLibExt.Complexity.NPComplete.OneInThreeSatMemNP
public import CSLibExt.Computability.Complexity.Karp.ThreeSat

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OneInThreeSat

/-!
# 1-IN-3-SAT is NP-complete

A 3-CNF formula: every clause has exactly three literals. The question is whether some
assignment makes exactly one literal true in every clause.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from 3SAT
(`Cslib.Complexity.Karp.sat3Dec`). `oneInThreeSat_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.OneInThreeSatMemNP`.
-/

/-- **3SAT reduces to 1-IN-3-SAT.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), ONE-IN-THREE 3-SAT; T. J.
Schaefer, "The complexity of satisfiability problems" (1978). -/
public theorem_wanted sat3Dec_polyManyOneRed_oneInThreeSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec oneInThreeSatDec

end MetaMathlibExt.Complexity.NPComplete.OneInThreeSat
