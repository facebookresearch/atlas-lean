/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedKNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of MINIMUM BROADCAST TIME FOR FIXED K -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeFixedKNPComplete

open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK

example (K : ℕ) (hK : 4 ≤ K) :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete (minimumBroadcastTimeFixedKDec K) :=
  minimumBroadcastTimeFixedK_npComplete K hK

-- The smallest admissible bound, `K = 4`.
example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    (minimumBroadcastTimeFixedKDec 4) :=
  minimumBroadcastTimeFixedK_npComplete 4 le_rfl

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example (K : ℕ) (hK : 4 ≤ K) : Cslib.Complexity.NPComplete (minimumBroadcastTimeFixedKDec K) :=
  minimumBroadcastTimeFixedK_npComplete K hK

-- Membership in NP and NP-hardness.
example (K : ℕ) (hK : 4 ≤ K) : minimumBroadcastTimeFixedKDec K ∈ Cslib.Complexity.NP :=
  (minimumBroadcastTimeFixedK_npComplete K hK).1

example (K : ℕ) (hK : 4 ≤ K) : Cslib.Complexity.NPHard (minimumBroadcastTimeFixedKDec K) :=
  (minimumBroadcastTimeFixedK_npComplete K hK).2

-- SAT reduces to the problem through NP-hardness.
example (K : ℕ) (hK : 4 ≤ K) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (minimumBroadcastTimeFixedKDec K) :=
  (minimumBroadcastTimeFixedK_npComplete K hK).2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeFixedKNPComplete
