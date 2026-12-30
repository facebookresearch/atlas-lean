/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP
import CSLibExt.Complexity.NPComplete.MinimumStringAttractorHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MINIMUM STRING ATTRACTOR is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

/-- **MINIMUM STRING ATTRACTOR is NP-complete.** The decision problem over bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: D. Kempa and N. Prezza, "At the roots of dictionary compression: string attractors",
Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 827-840,
doi:10.1145/3188745.3188814; full version arXiv:1710.10964, Definition 3.1 (string attractor),
Section 4 (the language `ATTRACTOR`) and Theorem 4.2 (with `k = n`). -/
public theorem minimumStringAttractor_npComplete :
    Cslib.Complexity.NPComplete minimumStringAttractorDec :=
  Cslib.Complexity.NPComplete.mk minimumStringAttractor_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumStringAttractor)

end MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor
