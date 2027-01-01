/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinMaxDisjointConnectingPathsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinMaxDisjointConnectingPathsHardness
import CSLibExt.Complexity.NPComplete.MinMaxDisjointConnectingPathsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM MAXIMUM DISJOINT CONNECTING PATHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths

/-- **MINIMUM MAXIMUM DISJOINT CONNECTING PATHS is NP-complete.** The decision problem MINIMUM
MAXIMUM DISJOINT CONNECTING PATHS belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Li, McCormick and Simchi-Levi (1990), whose two disjoint paths may include the edge $\{s,
t\}$, as here; Crescenzi and Kann, MINIMUM MAXIMUM DISJOINT CONNECTING PATHS, whose paths each have
at least one internal vertex, so the one-edge path is excluded there. -/
public theorem minMaxDisjointConnectingPaths_npComplete :
    Cslib.Complexity.NPComplete minMaxDisjointConnectingPathsDec :=
  Cslib.Complexity.NPComplete.mk minMaxDisjointConnectingPaths_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minMaxDisjointConnectingPaths)

end MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths
