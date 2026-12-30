/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationMemNP
import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationSatDecPolyManyOneRedStrongConnectivityAugmentation
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# STRONG CONNECTIVITY AUGMENTATION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation

/-- **STRONG CONNECTIVITY AUGMENTATION is NP-complete.** The decision problem, with the weights and
the bound `B` on the total weight of the added arcs included in the input, belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem strongConnectivityAugmentation_npComplete :
    Cslib.Complexity.NPComplete strongConnectivityAugmentationDec :=
  Cslib.Complexity.NPComplete.mk strongConnectivityAugmentation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_strongConnectivityAugmentation)

end MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation
