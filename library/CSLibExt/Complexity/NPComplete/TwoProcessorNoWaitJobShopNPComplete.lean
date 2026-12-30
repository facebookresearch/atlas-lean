/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopSatDecPolyManyOneRedTwoProcessorNoWaitJobShop
import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING is NP-complete

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, p. 242
  (comment), with JOB-SHOP SCHEDULING [SS18].
- S. Sahni and Y. Cho, "Complexity of scheduling shops with no wait in process", Mathematics of
  Operations Research 4 (1979), 448-457, doi:10.1287/moor.4.4.448.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop

/-- The decision problem TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem twoProcessorNoWaitJobShop_npComplete :
    Cslib.Complexity.NPComplete twoProcessorNoWaitJobShopDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorNoWaitJobShop_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorNoWaitJobShop)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop
