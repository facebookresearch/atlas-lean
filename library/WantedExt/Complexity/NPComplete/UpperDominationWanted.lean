/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# UPPER DOMINATION is NP-complete

Source:
G. A. Cheston, G. Fricke, S. T. Hedetniemi and D. P. Jacobs, "On the computational complexity of
upper fractional domination", Discrete Applied Mathematics 27(3) (1990), 195-207,
doi:10.1016/0166-218X(90)90065-K.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UpperDominationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpperDomination

open MetaMathlibExt.Complexity.NPComplete.DominatingSet (DominatingSetInstance Graph)

/-!
# UPPER DOMINATION is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K ≤ |V|`.

QUESTION: does `G` have a minimal dominating set of size at least `K`, that is, a set `V' ⊆ V`
with `|V'| ≥ K` such that every vertex outside `V'` has a neighbor in `V'` and no proper subset
of `V'` has this property? Equivalently, is the upper domination number `Γ(G)` at least `K`?

Cheston, Fricke, Hedetniemi and Jacobs (1990, abstract) study "`Γ(G)`, the maximum cardinality
of a minimal dominating set in a graph `G = (V, E)`" and show that "the decision problems
corresponding to the problems of computing `Γ(G)` and `Γ_f(G)` are NP-complete". Membership in
NP: the certificate lists the vertices outside `V'`. Each is incident to an edge, even when the
binary vertex count allows many isolated vertices. Minimality is tested by deleting one selected
endpoint at a time; no isolated vertex can be deleted.
`K ≤ |V|` follows the convention of Garey and Johnson: for `K > |V|` the answer is trivially no.

The instance, the graph and the simple-graph condition are those of
`CSLibExt.Complexity.NPComplete.DominatingSetDefs` ([GT2]: `DominatingSet.DominatingSetInstance`,
a vertex count `n`, vertices `Fin n`, an edge list and the bound `K`; `DominatingSet.Graph`;
`DominatingSet.WellFormed`); only the question differs. Domination is `SimpleGraph.IsDominating` of
`MathlibExt.Combinatorics.SimpleGraph.Domination`, and minimality is Mathlib's `Minimal`
(inclusion-minimal among dominating vertex sets).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

`CSLibExt.Complexity.NPComplete.UpperDominationMemNP` proves membership in `Cslib.Complexity.NP`.
This module states the remaining polynomial-time many-one reduction from SAT
(`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to UPPER DOMINATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Cheston, Fricke, Hedetniemi and Jacobs (1990). -/
public theorem_wanted satDec_polyManyOneRed_upperDomination :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec upperDominationDec

end MetaMathlibExt.Complexity.NPComplete.UpperDomination
