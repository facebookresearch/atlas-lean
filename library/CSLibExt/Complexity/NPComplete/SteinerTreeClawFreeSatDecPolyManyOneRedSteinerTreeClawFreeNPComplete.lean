/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeClawFreeSatDecPolyManyOneRedSteinerTreeClawFree
import CSLibExt.Complexity.NPComplete.SteinerTreeClawFreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# STEINER TREE IN GRAPHS (unit weights) for claw-free graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeClawFree

/-- **STEINER TREE IN GRAPHS (unit weights) for claw-free graphs is NP-complete.** The decision
problem, with the terminals and the bound `K` on the number of edges included in the input, belongs
to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem steinerTreeClawFree_npComplete :
    Cslib.Complexity.NPComplete steinerTreeClawFreeDec :=
  Cslib.Complexity.NPComplete.mk steinerTreeClawFree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_steinerTreeClawFree)

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeClawFree
