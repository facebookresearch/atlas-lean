/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OpenShopSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.OpenShopSchedulingHardness
import CSLibExt.Complexity.NPComplete.OpenShopSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# OPEN-SHOP SCHEDULING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling

/-- **OPEN-SHOP SCHEDULING is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS14] OPEN-SHOP SCHEDULING.

Source: T. Gonzalez and S. Sahni, "Open shop scheduling to minimize finish time", Journal of
the ACM 23 (1976), 665-679, doi:10.1145/321978.321985. -/
public theorem openShopScheduling_npComplete :
    Cslib.Complexity.NPComplete openShopSchedulingDec :=
  Cslib.Complexity.NPComplete.mk openShopScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_openShopScheduling)

end MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling
