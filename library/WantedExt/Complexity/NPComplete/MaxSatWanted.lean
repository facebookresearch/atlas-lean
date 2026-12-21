/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM SATISFIABILITY is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), MAXIMUM SATISFIABILITY.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaxSatDefs
public import CSLibExt.Complexity.NPComplete.MaxSatMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxSat

/-!
# MAXIMUM SATISFIABILITY is NP-complete

A CNF formula (clauses of any length) and a bound `K`. The question is whether some assignment
satisfies at least `K` clauses.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `maxSat_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.MaxSatMemNP`.
-/

/-- **SAT reduces to MAXIMUM SATISFIABILITY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), MAXIMUM SATISFIABILITY. -/
public theorem_wanted satDec_polyManyOneRed_maxSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxSatDec

end MetaMathlibExt.Complexity.NPComplete.MaxSat
