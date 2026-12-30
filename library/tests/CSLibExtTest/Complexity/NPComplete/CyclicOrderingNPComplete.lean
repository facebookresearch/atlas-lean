/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CyclicOrderingNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of CYCLIC ORDERING -/

namespace CSLibExtTest.Complexity.NPComplete.CyclicOrderingNPComplete

open MetaMathlibExt.Complexity.NPComplete.CyclicOrdering

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete cyclicOrderingDec :=
  cyclicOrdering_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete cyclicOrderingDec :=
  cyclicOrdering_npComplete

-- Membership in NP and NP-hardness.
example : cyclicOrderingDec ∈ Cslib.Complexity.NP :=
  cyclicOrdering_npComplete.1

example : Cslib.Complexity.NPHard cyclicOrderingDec :=
  cyclicOrdering_npComplete.2

-- SAT reduces to CYCLIC ORDERING through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec cyclicOrderingDec :=
  cyclicOrdering_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.CyclicOrderingNPComplete
