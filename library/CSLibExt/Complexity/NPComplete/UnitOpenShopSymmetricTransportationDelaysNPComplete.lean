/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays
import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelaysMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNIT-TIME OPEN SHOP WITH SYMMETRIC TRANSPORTATION DELAYS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays

/-- **UNIT-TIME OPEN SHOP WITH SYMMETRIC TRANSPORTATION DELAYS is NP-complete.** The decision
problem on bitstrings belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source: V. J. Rayward-Smith and D. Rebaine, "Open shop scheduling with delays", RAIRO
Informatique théorique et Applications 26 (1992), 439-447, doi:10.1051/ita/1992260504391,
Section 2, problem OmDU and Theorem 2.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Open-shop
problems with transportation delays" (University of Osnabrück), problem
`O|p_ij=1;t_kl=t_lk|C_max`, minimal strongly NP-hard, credited to Rayward-Smith and Rebaine
(1992). -/
public theorem unitOpenShopSymmetricTransportationDelays_npComplete :
    Cslib.Complexity.NPComplete unitOpenShopSymmetricTransportationDelaysDec :=
  Cslib.Complexity.NPComplete.mk unitOpenShopSymmetricTransportationDelays_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitOpenShopSymmetricTransportationDelays)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays
