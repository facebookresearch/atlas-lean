/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationHardness
import CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationMemNP

/-!
# BOUNDED DIAMETER AUGMENTATION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation

/-- **BOUNDED DIAMETER AUGMENTATION is NP-complete.** The decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web
edition (2000), problem MINIMUM BOUNDED DIAMETER AUGMENTATION.
C.-L. Li, S. T. McCormick and D. Simchi-Levi, "On the minimum-cardinality-bounded-diameter and
the bounded-cardinality-minimum-diameter edge addition problems", Operations Research Letters
11 (1992), 303-308, doi:10.1016/0167-6377(92)90007-P. -/
public theorem boundedDiameterAugmentation_npComplete :
    Cslib.Complexity.NPComplete boundedDiameterAugmentationDec :=
  Cslib.Complexity.NPComplete.mk boundedDiameterAugmentation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_boundedDiameterAugmentation)

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation
