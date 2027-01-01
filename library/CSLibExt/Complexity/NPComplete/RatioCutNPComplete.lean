/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RatioCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.RatioCutHardness
import CSLibExt.Complexity.NPComplete.RatioCutMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# RATIO CUT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.RatioCut

/-- **RATIO CUT is NP-complete.** The following problem belongs to NP, and every decision problem in
NP reduces to it by a polynomial-time many-one reduction: given a graph with edge capacities in `ℕ`,
pairs of distinct vertices with demands in `ℕ`, and a positive integer `K`, is there a cut whose
separated pairs have positive total demand and whose capacity is at most `K` times that demand?

Source: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, MINIMUM
RATIO-CUT. D. W. Matula and F. Shahrokhi, "Sparsest cuts and bottlenecks in graphs", Discrete
Applied Mathematics 27 (1990), 113-123, doi:10.1016/0166-218X(90)90133-W. A. Gupta, K. Talwar and D.
Witmer, "Sparsest cut on bounded treewidth graphs: algorithms and hardness results", STOC 2013,
281-290, doi:10.1145/2488608.2488644 (Section 1, recording the result). -/
public theorem ratioCut_npComplete : Cslib.Complexity.NPComplete ratioCutDec :=
  Cslib.Complexity.NPComplete.mk ratioCut_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_ratioCut)

end MetaMathlibExt.Complexity.NPComplete.RatioCut
