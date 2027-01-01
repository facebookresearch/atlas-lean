/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumKCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumKCutHardness
import CSLibExt.Complexity.NPComplete.MinimumKCutMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM k-CUT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKCut

/-- **MINIMUM k-CUT is NP-complete.** The following problem belongs to NP, and every decision
problem in NP reduces to it by a polynomial-time many-one reduction: given a graph `G = (V, E)` with
edge weights in `ℕ`, an integer `k` with `2 ≤ k ≤ |V|`, and a bound `B`, can `V` be split into `k`
nonempty sets so that the edges joining different sets have total weight at most `B`?

Source: O. Goldschmidt and D. S. Hochbaum, "A polynomial algorithm for the k-cut problem for fixed
k", Mathematics of Operations Research 19 (1994), 24-37, doi:10.1287/moor.19.1.24. -/
public theorem minimumKCut_npComplete : Cslib.Complexity.NPComplete minimumKCutDec :=
  Cslib.Complexity.NPComplete.mk minimumKCut_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumKCut)

end MetaMathlibExt.Complexity.NPComplete.MinimumKCut
