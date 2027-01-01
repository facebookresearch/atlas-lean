/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BalancedBicliqueNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of BALANCED BICLIQUE -/

namespace CSLibExtTest.Complexity.NPComplete.BalancedBicliqueNPComplete

open MetaMathlibExt.Complexity.NPComplete.BalancedBiclique

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete balancedBicliqueDec :=
  balancedBiclique_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete balancedBicliqueDec :=
  balancedBiclique_npComplete

-- Membership in NP and NP-hardness.
example : balancedBicliqueDec ∈ Cslib.Complexity.NP :=
  balancedBiclique_npComplete.1

example : Cslib.Complexity.NPHard balancedBicliqueDec :=
  balancedBiclique_npComplete.2

-- SAT reduces to BALANCED BICLIQUE through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec balancedBicliqueDec :=
  balancedBiclique_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.BalancedBicliqueNPComplete
