/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM BISECTION on unit disk graphs is NP-complete

Source:
J. Díaz and G. B. Mertzios, "Minimum bisection is NP-hard on unit disk graphs", Information and
Computation 256 (2017), 83-92, doi:10.1016/j.ic.2017.04.010 (conference version MFCS 2014,
LNCS 8635, 251-262, doi:10.1007/978-3-662-44465-8_22; preprint arXiv:1404.0117).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs

/-!
# MINIMUM BISECTION on unit disk graphs is NP-complete

INSTANCE: a unit disk graph `G = (V, E)` given with a unit disk representation, and a positive
integer `K`. QUESTION: is there a bisection of `G`, a partition of `V` into two sets of sizes
`⌊|V| / 2⌋` and `⌈|V| / 2⌉`, with at most `K` edges between the two sets?

Díaz and Mertzios prove MIN-BISECTION NP-hard on unit disk graphs. Recognizing unit disk graphs
is NP-hard, so, as in `WantedExt.Complexity.NPComplete.MaxCutUnitDiskGraphsWanted`, the
instance carries the representation; the instance and its well-formedness are that module's,
reused unchanged: distinct disk centers with rational coordinates (`RatCode`), a simple edge list
on the vertices `0, …, |P| - 1` equal to the unit disk graph of the centers, and `K` positive
(as there; the case `K = 0` is not needed for hardness). The question is MINIMUM BISECTION's
(`WantedExt.Complexity.NPComplete.MinBisectionWanted`) on `(|P|, E, K)`: a set `S` of
`⌊|P| / 2⌋` vertices such that no `K + 1` edges cross between `S` and its complement. That
module's well-formedness requires `|V|` even; Díaz and Mertzios define a bisection for every
`|V|` (part sizes `⌊|V| / 2⌋` and `⌈|V| / 2⌉`), so only its question is reused. Membership in
NP: the set `S` is the certificate.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction from SAT. The decision problem is in
`CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsDefs`, and membership in NP is proved in
`CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsMemNP`.
-/

/-- **SAT reduces to MINIMUM BISECTION on unit disk graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Díaz and Mertzios (2017). -/
public theorem_wanted satDec_polyManyOneRed_minBisectionUnitDiskGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minBisectionUnitDiskGraphsDec

end MetaMathlibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphs
