/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicSubgraphNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of CUBIC SUBGRAPH -/

namespace CSLibExtTest.Complexity.NPComplete.CubicSubgraphNPComplete

open MetaMathlibExt.Complexity.NPComplete.CubicSubgraph

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete cubicSubgraphDec :=
  cubicSubgraph_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete cubicSubgraphDec :=
  cubicSubgraph_npComplete

-- Membership in NP and NP-hardness.
example : cubicSubgraphDec ∈ Cslib.Complexity.NP :=
  cubicSubgraph_npComplete.1

example : Cslib.Complexity.NPHard cubicSubgraphDec :=
  cubicSubgraph_npComplete.2

-- SAT reduces to CUBIC SUBGRAPH through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec cubicSubgraphDec :=
  cubicSubgraph_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.CubicSubgraphNPComplete
