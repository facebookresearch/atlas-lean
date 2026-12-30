/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuotientCutMemNP
import CSLibExt.Complexity.NPComplete.QuotientCutHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# QUOTIENT CUT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuotientCut

/-- **QUOTIENT CUT is NP-complete.** The following problem belongs to NP, and every decision problem
in NP reduces to it by a polynomial-time many-one reduction: given a graph with vertex weights and
edge costs in `ℕ` and a positive integer `K`, is there a cut whose two sides both have positive
weight and whose cost is at most `K` times the smaller of these two weights?

Source: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, MINIMUM
QUOTIENT CUT. J. K. Park and C. A. Phillips, "Finding minimum-quotient cuts in planar graphs",
Proceedings of the 25th Annual ACM Symposium on Theory of Computing (STOC 1993), 766-775,
doi:10.1145/167088.167284. -/
public theorem quotientCut_npComplete : Cslib.Complexity.NPComplete quotientCutDec :=
  Cslib.Complexity.NPComplete.mk quotientCut_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_quotientCut)

end MetaMathlibExt.Complexity.NPComplete.QuotientCut
