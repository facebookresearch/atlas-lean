/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# k-CENTER (GENERALIZED, NONMETRIC) is NP-complete

Source:
O. Kariv and S. L. Hakimi, "An algorithmic approach to network location problems. I: The
p-centers", SIAM Journal on Applied Mathematics 37 (1979), 513-538.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KCenterDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KCenter

/-!
# k-CENTER (GENERALIZED, NONMETRIC) is NP-complete

Generalized, nonmetric k-center: client-to-location costs (an arbitrary rectangular matrix of
natural numbers, one row per client, no metric assumed, clients and facilities distinct sets),
a bound `K` on the number of open locations, and a radius `B`. The question is whether at most
`K` locations can be opened so that every client is within cost `B` of an open location. The
metric p-center problem of Kariv-Hakimi is the special case of a metric cost matrix; hardness
follows from that subclass (e.g. the dominating-set reduction with costs 1 on edges, 2 on
nonedges, 0 on the diagonal, radius 1).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **k-CENTER (GENERALIZED, NONMETRIC) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted kCenter_mem_NP :
    kCenterDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to k-CENTER (GENERALIZED, NONMETRIC).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: O. Kariv and S. L. Hakimi, "An algorithmic approach to
network location problems. I: The p-centers", SIAM Journal on Applied Mathematics 37 (1979),
513-538. -/
public theorem_wanted satDec_polyManyOneRed_kCenter :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kCenterDec

end MetaMathlibExt.Complexity.NPComplete.KCenter
