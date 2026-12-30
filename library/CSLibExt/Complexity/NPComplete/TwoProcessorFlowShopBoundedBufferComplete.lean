/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBufferDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBufferHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBufferMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer

/-- **TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER is NP-complete.** The decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS17] TWO-PROCESSOR FLOW-SHOP WITH BOUNDED
BUFFER (with the definitions of [SS1], [SS14] and [SS15]).

Source: C. H. Papadimitriou and P. C. Kanellakis, "Flowshop scheduling with limited temporary
storage", Journal of the ACM 27 (1980), 533-549, doi:10.1145/322203.322213. -/
public theorem twoProcessorFlowShopBoundedBuffer_npComplete :
    Cslib.Complexity.NPComplete twoProcessorFlowShopBoundedBufferDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorFlowShopBoundedBuffer_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorFlowShopBoundedBuffer)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer
