/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopSatDecPolyManyOneRedThreeProcessorUnitJobShop
import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# THREE-PROCESSOR UNIT-LENGTH JOB-SHOP SCHEDULING is NP-complete

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), p. 242, problem [SS18] JOB-SHOP SCHEDULING, comment.
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Computational complexity of discrete optimization
  problems", Annals of Discrete Mathematics 4 (1979), 121-140, doi:10.1016/S0167-5060(08)70821-5
  (cited by Garey and Johnson as [Lenstra and Rinnooy Kan, 1978b]).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `j_nop`, entry
  `J3|p_ij=1|C_max` (minimal NP-hard in the strong sense, citing Lenstra and Rinnooy Kan 1979).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop

/-- The decision problem THREE-PROCESSOR UNIT-LENGTH JOB-SHOP SCHEDULING belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem threeProcessorUnitJobShop_npComplete :
    Cslib.Complexity.NPComplete threeProcessorUnitJobShopDec :=
  Cslib.Complexity.NPComplete.mk threeProcessorUnitJobShop_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeProcessorUnitJobShop)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop
