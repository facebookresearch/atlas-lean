/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetHardness
import CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetMemNP

/-!
# NP-completeness of directed k-PATH-FREE DOMINATING SET

The parameter `k` counts vertices of a simple directed path and is fixed outside the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet

/-- **Directed k-PATH-FREE DOMINATING SET is NP-complete for every fixed $k \ge 2$.**
For each such natural number $k$, the problem asks whether a directed graph has a vertex set
that sends an arc to each vertex outside it and contains no simple directed path on $k$ vertices.
The decision problem belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: R. Bar-Yehuda and U. Vishkin, "Complexity of finding k-path-free dominating sets in
graphs", Information Processing Letters 14 (1982), 228–232 (not read; unverified). -/
public theorem kPathFreeDominatingSet_npComplete (k : ℕ) (hk : 2 ≤ k) :
    Cslib.Complexity.NPComplete (kPathFreeDominatingSetDec k) :=
  Cslib.Complexity.NPComplete.mk (kPathFreeDominatingSet_mem_NP k hk)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_kPathFreeDominatingSet k hk))

end MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet
