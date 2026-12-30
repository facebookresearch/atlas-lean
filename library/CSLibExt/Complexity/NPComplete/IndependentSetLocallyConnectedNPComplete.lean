/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentSetLocallyConnectedDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IndependentSetLocallyConnectedMemNP
import CSLibExt.Complexity.NPComplete.IndependentSetLocallyConnectedSatDecPolyManyOneRedIndependentSetLocallyConnected

/-!
# INDEPENDENT SET on locally connected graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected

/-- **INDEPENDENT SET on locally connected graphs is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET (the parent problem).
ISGCI, *Information System on Graph Classes and their Inclusions*, class "locally connected"
(gc_932, https://www.graphclasses.org/classes/gc_932.html), problem Independent set:
NP-complete, reference [1506] (a note communicated by P. Irzhavski). -/
public theorem independentSetLocallyConnected_npComplete :
    Cslib.Complexity.NPComplete independentSetLocallyConnectedDec :=
  Cslib.Complexity.NPComplete.mk independentSetLocallyConnected_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_independentSetLocallyConnected)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected
