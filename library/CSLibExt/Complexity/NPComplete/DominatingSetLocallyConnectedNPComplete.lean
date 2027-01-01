/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetLocallyConnectedDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DominatingSetLocallyConnectedMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetLocallyConnectedSatDecPolyManyOneRedDominatingSetLocallyConnected

/-!
# DOMINATING SET on locally connected graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected

/-- **DOMINATING SET on locally connected graphs is NP-complete.** The input specifies a size
bound `K` with `1 ≤ K ≤ n` for a graph on `n` vertices. The bitstring decision problem belongs
to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET. ISGCI, *Information System
on Graph Classes and their Inclusions*, class `gc_932` (locally connected,
https://www.graphclasses.org/classes/gc_932.html), problem Domination: NP-complete, with its
note 1506 (communicated by A. Leitert). -/
public theorem dominatingSetLocallyConnected_npComplete :
    Cslib.Complexity.NPComplete dominatingSetLocallyConnectedDec :=
  Cslib.Complexity.NPComplete.mk dominatingSetLocallyConnected_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_dominatingSetLocallyConnected)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected
