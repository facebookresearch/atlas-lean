/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FloodItDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FloodItHardness
import CSLibExt.Complexity.NPComplete.FloodItMemNP

/-!
# FLOOD-IT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FloodIt

/-- **FLOOD-IT is NP-complete.** For every number of colors `c ≥ 3`, the decision problem FLOOD-IT
with `c` colors, on bitstrings, belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: R. Clifford, M. Jalsenius, A. Montanaro, and B. Sach, "The complexity of flood filling
games", Theory of Computing Systems 50(1) (2012), 72-92, doi:10.1007/s00224-011-9339-2
(arXiv:1001.4420, Theorem 1). -/
public theorem floodIt_npComplete (c : ℕ) (hc : 3 ≤ c) :
    Cslib.Complexity.NPComplete (floodItDec c) :=
  Cslib.Complexity.NPComplete.mk (floodIt_mem_NP c)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_floodIt c hc))

end MetaMathlibExt.Complexity.NPComplete.FloodIt
