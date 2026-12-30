/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularHardness
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM LEAF SPANNING TREE on 4-regular graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular

/-- **MAXIMUM LEAF SPANNING TREE on 4-regular graphs is NP-complete.** The decision problem MAXIMUM
LEAF SPANNING TREE on 4-regular graphs belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND2]; Reich (2016). -/
public theorem maximumLeafSpanningTreeFourRegular_npComplete :
    Cslib.Complexity.NPComplete maximumLeafSpanningTreeFourRegularDec :=
  Cslib.Complexity.NPComplete.mk maximumLeafSpanningTreeFourRegular_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumLeafSpanningTreeFourRegular)

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular
