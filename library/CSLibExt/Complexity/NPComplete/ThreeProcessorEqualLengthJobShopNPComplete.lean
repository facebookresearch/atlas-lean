/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopHardness
import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# THREE-PROCESSOR JOB-SHOP SCHEDULING WITH EQUAL TASK LENGTHS is NP-complete

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), p. 242, problem [SS18] JOB-SHOP SCHEDULING, comment.
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Computational complexity of discrete optimization
  problems", Annals of Discrete Mathematics 4 (1979), 121-140, doi:10.1016/S0167-5060(08)70821-5
  (cited by Garey and Johnson as [Lenstra and Rinnooy Kan, 1978b]).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop

/-- The decision problem THREE-PROCESSOR JOB-SHOP SCHEDULING WITH EQUAL TASK LENGTHS belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem threeProcessorEqualLengthJobShop_npComplete :
    Cslib.Complexity.NPComplete threeProcessorEqualLengthJobShopDec :=
  Cslib.Complexity.NPComplete.mk threeProcessorEqualLengthJobShop_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeProcessorEqualLengthJobShop)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop
