/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EnvyFreePricingUnitDemandDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.EnvyFreePricingUnitDemandHardness
import CSLibExt.Complexity.NPComplete.EnvyFreePricingUnitDemandMemNP

/-!
# ENVY-FREE PRICING for unit-demand consumers with unlimited supply is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand

/-- ENVY-FREE PRICING with nonnegative integer prices, unit-demand consumers and unlimited
supply is NP-complete.

Source: V. Guruswami, J. D. Hartline, A. R. Karlin, D. Kempe, C. Kenyon and F. McSherry, "On
profit-maximizing envy-free pricing", Proceedings of the Sixteenth Annual ACM-SIAM Symposium on
Discrete Algorithms (SODA 2005), 1164-1173, doi:10.5555/1070432.1070598 (Section 2, Definitions
2.1 and 2.2; Section 1; Theorem 3.1). -/
public theorem envyFreePricing_npComplete :
    Cslib.Complexity.NPComplete envyFreePricingDec :=
  Cslib.Complexity.NPComplete.mk envyFreePricing_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_envyFreePricing)

end MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand
