/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesNPComplete

open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    minimumCutLinearArrangementWeightedTreesDec :=
  minimumCutLinearArrangementWeightedTrees_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete minimumCutLinearArrangementWeightedTreesDec :=
  minimumCutLinearArrangementWeightedTrees_npComplete

-- Membership in NP and NP-hardness.
example : minimumCutLinearArrangementWeightedTreesDec ∈ Cslib.Complexity.NP :=
  minimumCutLinearArrangementWeightedTrees_npComplete.1

example : Cslib.Complexity.NPHard minimumCutLinearArrangementWeightedTreesDec :=
  minimumCutLinearArrangementWeightedTrees_npComplete.2

-- SAT reduces to the problem through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    minimumCutLinearArrangementWeightedTreesDec :=
  minimumCutLinearArrangementWeightedTrees_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesNPComplete
