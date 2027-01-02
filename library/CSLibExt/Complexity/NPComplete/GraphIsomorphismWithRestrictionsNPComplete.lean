/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsHardness
import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsMemNP

/-!
# GRAPH ISOMORPHISM WITH RESTRICTIONS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions

/-- **GRAPH ISOMORPHISM WITH RESTRICTIONS is NP-complete:** the decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: A. Lubiw, "Some NP-complete problems similar to graph isomorphism", SIAM Journal on
Computing 10 (1981), 11-21, doi:10.1137/0210002. V. Arvind, J. Köbler, S. Kuhnert and J. Torán,
"Finding small weight isomorphisms with additional constraints is fixed-parameter tractable",
IPEC 2017, LIPIcs 89 (2018), 2:1-2:13, doi:10.4230/LIPIcs.IPEC.2017.2 (abstract). -/
public theorem graphIsomorphismWithRestrictions_npComplete :
    Cslib.Complexity.NPComplete graphIsomorphismWithRestrictionsDec :=
  Cslib.Complexity.NPComplete.mk graphIsomorphismWithRestrictions_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_graphIsomorphismWithRestrictions)

end MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions
