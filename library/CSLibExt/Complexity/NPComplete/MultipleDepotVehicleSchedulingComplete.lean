/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingHardness
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MULTIPLE-DEPOT VEHICLE SCHEDULING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling

/-- **MULTIPLE-DEPOT VEHICLE SCHEDULING is NP-complete.** The decision problem over bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: A. A. Bertossi, P. Carraresi and G. Gallo, "On some matching problems arising in vehicle
scheduling models", Networks 17 (1987), 271-281, doi:10.1002/net.3230170303.

Source: E. F. Olariu and C. Frăsinaru, "Multiple-depot vehicle scheduling problem heuristics",
arXiv:2004.14951 (2020), Section 1. -/
public theorem multipleDepotVehicleScheduling_npComplete :
    Cslib.Complexity.NPComplete multipleDepotVehicleSchedulingDec :=
  Cslib.Complexity.NPComplete.mk multipleDepotVehicleScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipleDepotVehicleScheduling)

end MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling
