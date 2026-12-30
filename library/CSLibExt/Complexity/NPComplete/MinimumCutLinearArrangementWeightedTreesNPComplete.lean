/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesDefs
import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees
import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees is NP-complete

This module proves `minimumCutLinearArrangementWeightedTrees_npComplete`: MINIMUM CUT LINEAR
ARRANGEMENT on edge-weighted trees is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees

/-- **MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees is NP-complete.** The decision problem
MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees belongs to NP, and every decision problem
$L$ in NP has a polynomial-time many-one reduction to it.

It follows from `minimumCutLinearArrangementWeightedTrees_mem_NP` and
`satDec_polyManyOneRed_minimumCutLinearArrangementWeightedTrees`, both in the namespace
`MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees`:
`Cslib.Complexity.NPHard.of_polyManyOneRed` carries the NP-hardness of SAT from
`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete` along the reduction.

Source: derived here from the repository page `minimum-cut-linear-arrangement-weighted-4.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/`
(subfolder `width-parameters-linear-layouts-and-grid-embeddings/minimum-cut-linear-arrangement/`),
which credits Monien and Sudborough (1988) (not read; unverified). -/
public theorem minimumCutLinearArrangementWeightedTrees_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
      minimumCutLinearArrangementWeightedTreesDec :=
  ⟨minimumCutLinearArrangementWeightedTrees_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumCutLinearArrangementWeightedTrees⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees
