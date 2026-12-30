/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityDefs
import CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityHardness
import CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# STEINER TREE IN GRAPHS (unit weights) on comparability graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability

/-- **STEINER TREE IN GRAPHS (unit weights) on comparability graphs is NP-complete.** The decision
problem, with the terminals and the bound `B` on the number of edges of the tree included in the
input, belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction. -/
public theorem steinerTreeComparability_npComplete :
    Cslib.Complexity.NPComplete steinerTreeComparabilityDec :=
  Cslib.Complexity.NPComplete.mk steinerTreeComparability_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_steinerTreeComparability)

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability
