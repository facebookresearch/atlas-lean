/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CAPACITATED ARC ROUTING is NP-complete

Source:
B. L. Golden and R. T. Wong, "Capacitated arc routing problems", Networks 11 (1981), 305-315,
doi:10.1002/net.3230110308 (introduces the problem and shows it NP-hard);
R. van Bevern, S. Hartung, A. Nichterlein, and M. Sorge, "Constant-factor approximations for
Capacitated Arc Routing without triangle inequality", Operations Research Letters 42 (2014),
290-292, doi:10.1016/j.orl.2014.05.002, arXiv:1404.3660 (the problem statement used here);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND27] RURAL POSTMAN (the special case with
unbounded capacity; J. K. Lenstra and A. H. G. Rinnooy Kan, Networks 6 (1976), 273-280).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CapacitatedArcRoutingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedArcRouting

/-!
# CAPACITATED ARC ROUTING is NP-complete

INSTANCE: an undirected graph `G = (V, E)`, a vehicle depot vertex `v₀ ∈ V`, edge costs
`c(e) ≥ 0` and edge demands `d(e) ≥ 0` for every `e ∈ E`, a vehicle capacity `W`, and a bound
`B`. QUESTION: is there a collection of routes, each a closed walk in `G` through the depot
`v₀` (the route of one vehicle), and a serving assignment, such that each route serves a set
of edges on it of total demand at most `W`, each edge `e` with `d(e) > 0` is served by exactly
one route, and the total cost of the routes is at most `B`?

This is the decision version of the optimization problem of Golden and Wong, as stated by
van Bevern, Hartung, Nichterlein, and Sorge. A route may traverse an edge without serving it,
and may traverse an edge several times; its cost counts the cost of every traversal. Routes
are given as a family indexed by the vehicles `Fin m` (two vehicles may drive the same walk),
each a Mathlib `SimpleGraph.Walk v₀ v₀`. The serving assignment maps every edge to the vehicle
that serves it; an edge of demand `0` need not lie on that route and adds `0` to its load, so
only the edges with `d(e) > 0` are constrained, as in the source. Binary encoding of all
numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **CAPACITATED ARC ROUTING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted capacitatedArcRouting_mem_NP :
    capacitatedArcRoutingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CAPACITATED ARC ROUTING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Golden and Wong (1981); van Bevern, Hartung, Nichterlein,
and Sorge (2014); Garey and Johnson (1979), [ND27] (special case). -/
public theorem_wanted satDec_polyManyOneRed_capacitatedArcRouting :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec capacitatedArcRoutingDec

end MetaMathlibExt.Complexity.NPComplete.CapacitatedArcRouting
