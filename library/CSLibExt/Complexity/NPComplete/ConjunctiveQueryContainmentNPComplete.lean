/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentDefs
import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentMemNP
import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentSatDecPolyManyOneRedConjunctiveQueryContainment
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# CONJUNCTIVE QUERY CONTAINMENT is NP-complete

`conjunctiveQueryContainment_npComplete` combines membership in NP with the reduction from SAT,
as `CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsNPComplete` does for DOMINATING SET on
split graphs.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment

/-- **CONJUNCTIVE QUERY CONTAINMENT is NP-complete.** The decision problem CONJUNCTIVE QUERY
CONTAINMENT, which asks for a well-formed pair of conjunctive queries $Q_1$, $Q_2$ whether $Q_1$
is contained in $Q_2$, belongs to NP, and every decision problem $L$ in NP has a polynomial-time
many-one reduction to it.

Derived here from `conjunctiveQueryContainment_mem_NP` and
`satDec_polyManyOneRed_conjunctiveQueryContainment` with the Cook–Levin theorem.

Source: A. K. Chandra and P. M. Merlin, *Optimal implementation of conjunctive queries in
relational data bases*, Proceedings of the 9th Annual ACM Symposium on Theory of Computing
(STOC 1977), 77-90, doi:10.1145/800105.803397 (not read; unverified); [S. Abiteboul, R. Hull and
V. Vianu, *Foundations of Databases* (Theorem 6.2.10(a))][abiteboul1995foundations] (not read;
unverified). -/
theorem conjunctiveQueryContainment_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete conjunctiveQueryContainmentDec :=
  -- Membership in NP, and NP-hardness carried from SAT (Cook–Levin) along the reduction.
  ⟨conjunctiveQueryContainment_mem_NP, Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_conjunctiveQueryContainment⟩

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment
