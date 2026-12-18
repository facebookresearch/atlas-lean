/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EFFICIENT DOMINATION (PERFECT CODE) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), EFFICIENT DOMINATION; D.
G. Corneil and Y. Perl, "Clustering and domination in perfect graphs" (1984) and the perfect-
code literature.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EfficientDominationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EfficientDomination

/-!
# EFFICIENT DOMINATION (PERFECT CODE) is NP-complete

An undirected graph. The question is whether the graph has an efficient dominating set (a
perfect code): a set `S` such that every vertex has exactly one closed neighbor in `S`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The remaining statement is membership in `Cslib.Complexity.NP`. The reduction from SAT is
`satDec_polyManyOneRed_efficientDomination` in
`CSLibExt.Complexity.NPComplete.EfficientDominationHardness`.
-/

/-- **EFFICIENT DOMINATION (PERFECT CODE) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted efficientDomination_mem_NP :
    efficientDominationDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.EfficientDomination
