/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UniformSparsestCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UniformSparsestCutMemNP
import CSLibExt.Complexity.NPComplete.UniformSparsestCutSatDecPolyManyOneRedUniformSparsestCut
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNIFORM SPARSEST CUT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut

/-- **UNIFORM SPARSEST CUT is NP-complete.** The following problem belongs to NP, and every decision
problem in NP reduces to it by a polynomial-time many-one reduction: given a graph `G = (V, E)` and
a positive rational `r`, is there a set `S ⊆ V` with `0 < |S| < |V|` such that at most
`r * |S| * |V - S|` edges join `S` to `V - S`?

Source: D. W. Matula and F. Shahrokhi, "Sparsest cuts and bottlenecks in graphs", Discrete Applied
Mathematics 27 (1990), 113-123, doi:10.1016/0166-218X(90)90133-W. A. Gupta, K. Talwar and D. Witmer,
"Sparsest cut on bounded treewidth graphs: algorithms and hardness results", STOC 2013,
doi:10.1145/2488608.2488644 (Section 1, recording the result). -/
public theorem uniformSparsestCut_npComplete : Cslib.Complexity.NPComplete uniformSparsestCutDec :=
  Cslib.Complexity.NPComplete.mk uniformSparsestCut_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_uniformSparsestCut)

end MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut
