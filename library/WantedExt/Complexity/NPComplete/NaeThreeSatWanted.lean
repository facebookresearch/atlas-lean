/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NOT-ALL-EQUAL 3-SAT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), NOT-ALL-EQUAL 3-SAT; T. J. Schaefer, "The complexity of satisfiability
problems" (1978).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NaeThreeSatDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.NaeThreeSat

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NaeThreeSat

/-!
# NOT-ALL-EQUAL 3-SAT is NP-complete

A 3-CNF formula: every clause has exactly three literals. The question is whether some
assignment makes every clause not-all-equal, that is, each clause has both a true and a false
literal.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`), one of the two halves of NP-completeness described in
`WantedExt/README.md`. The theorem `naeThreeSat_mem_NP`, membership in `Cslib.Complexity.NP`, is
proved in the module `NaeThreeSat` of `CSLibExt.Complexity.NPComplete`.
-/

/-- **SAT reduces to NOT-ALL-EQUAL 3-SAT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), NOT-ALL-EQUAL 3-SAT; T. J.
Schaefer, "The complexity of satisfiability problems" (1978). -/
public theorem_wanted satDec_polyManyOneRed_naeThreeSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec naeThreeSatDec

end MetaMathlibExt.Complexity.NPComplete.NaeThreeSat
