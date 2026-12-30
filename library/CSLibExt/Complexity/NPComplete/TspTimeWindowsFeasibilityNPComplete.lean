/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TspTimeWindowsFeasibilityMemNP
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TspTimeWindowsFeasibilityHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility

/-- **TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY is NP-complete.** The decision problem
TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY belongs to NP, and every decision problem in NP
has a polynomial-time many-one reduction to it.

Source: M. W. P. Savelsbergh, "Local search in routing problems with time windows", Annals of
Operations Research 4 (1985), 285-305, doi:10.1007/BF02022044; M. W. P. Savelsbergh, *Computer
Aided Routing*, CWI Tract 75, Centrum voor Wiskunde en Informatica, Amsterdam (1992), Section 4.1,
pp. 19-20. -/
public theorem tspTimeWindowsFeasibility_npComplete :
    Cslib.Complexity.NPComplete tspTimeWindowsFeasibilityDec :=
  Cslib.Complexity.NPComplete.mk tspTimeWindowsFeasibility_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_tspTimeWindowsFeasibility)

end MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility
