/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# INDEPENDENT DOMINATING SET is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), INDEPENDENT DOMINATING
SET (a small maximal independent set).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetDefs
public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

/-!
# INDEPENDENT DOMINATING SET is NP-complete

An undirected graph and a bound `K`. The question is whether some set of at most `K` vertices
is both independent (no edge inside the set) and dominating.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from
SAT (`Cslib.CookLevin.satDec`), one of the two halves of NP-completeness described in
`WantedExt/README.md`. The theorem `independentDominatingSet_mem_NP`, membership in
`Cslib.Complexity.NP`, is proved in the module `IndependentDominatingSetMemNP` of
`CSLibExt.Complexity.NPComplete`.
-/

/-- **SAT reduces to INDEPENDENT DOMINATING SET.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), INDEPENDENT DOMINATING SET (a small maximal independent set). -/
public theorem_wanted satDec_polyManyOneRed_independentDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentDominatingSetDec

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
