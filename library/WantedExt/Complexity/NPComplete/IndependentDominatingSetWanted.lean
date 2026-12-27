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

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

/-!
# INDEPENDENT DOMINATING SET is NP-complete

An undirected graph and a bound `K`. The question is whether some set of at most `K` vertices
is both independent (no edge inside the set) and dominating.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the remaining target: INDEPENDENT DOMINATING SET belongs to NP.
The polynomial-time many-one reduction from SAT is proved in
CSLibExt.Complexity.NPComplete.IndependentDominatingSetSatDecPolyManyOneRedIndependentDominatingSet.
-/

/-- **INDEPENDENT DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted independentDominatingSet_mem_NP :
    independentDominatingSetDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
