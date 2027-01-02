/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphContractabilityDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphContractability
import CSLibExt.Complexity.NPComplete.GraphContractabilityMemNP

/-!
# GRAPH CONTRACTABILITY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphContractability

/-- **GRAPH CONTRACTABILITY is NP-complete.**

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT51] GRAPH CONTRACTABILITY (attributed there to
R. Statman, unpublished, 1976). A. E. Brouwer and H. J. Veldman, "Contractibility and
NP-completeness", Journal of Graph Theory 11 (1987), 71-79, doi:10.1002/jgt.3190110111. -/
public theorem graphContractability_npComplete :
    Cslib.Complexity.NPComplete graphContractabilityDec :=
  Cslib.Complexity.NPComplete.mk graphContractability_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_graphContractability)

end MetaMathlibExt.Complexity.NPComplete.GraphContractability
