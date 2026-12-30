/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoHardness
import CSLibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # REGISTER SUFFICIENCY (out-degree at most 2) is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo

/-- **REGISTER SUFFICIENCY (out-degree at most 2) is NP-complete.** Given a directed acyclic
graph of out-degree at most two and a positive register bound, deciding whether a computation
fits within that bound is in NP. Every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [PO1] REGISTER SUFFICIENCY (comment: remains
NP-complete even if all vertices of $G$ have out-degree 2 or less). R. Sethi, "Complete register
allocation problems", SIAM Journal on Computing 4 (1975), 226-248, doi:10.1137/0204020. -/
public theorem registerSufficiencyOutDegreeTwo_npComplete :
    Cslib.Complexity.NPComplete registerSufficiencyOutDegreeTwoDec :=
  Cslib.Complexity.NPComplete.mk registerSufficiencyOutDegreeTwo_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_registerSufficiencyOutDegreeTwo)

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo
