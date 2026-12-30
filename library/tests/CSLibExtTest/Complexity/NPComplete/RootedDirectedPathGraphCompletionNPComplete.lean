/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of ROOTED DIRECTED PATH GRAPH COMPLETION -/

namespace CSLibExtTest.Complexity.NPComplete.RootedDirectedPathGraphCompletionNPComplete

open MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    rootedDirectedPathGraphCompletionDec :=
  rootedDirectedPathGraphCompletion_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete rootedDirectedPathGraphCompletionDec :=
  rootedDirectedPathGraphCompletion_npComplete

-- Membership in NP and NP-hardness.
example : rootedDirectedPathGraphCompletionDec ∈ Cslib.Complexity.NP :=
  rootedDirectedPathGraphCompletion_npComplete.1

example : Cslib.Complexity.NPHard rootedDirectedPathGraphCompletionDec :=
  rootedDirectedPathGraphCompletion_npComplete.2

-- SAT reduces to ROOTED DIRECTED PATH GRAPH COMPLETION through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    rootedDirectedPathGraphCompletionDec :=
  rootedDirectedPathGraphCompletion_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.RootedDirectedPathGraphCompletionNPComplete
