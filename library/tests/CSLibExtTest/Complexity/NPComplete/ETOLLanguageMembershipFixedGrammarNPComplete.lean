/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammarNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of membership for some fixed ε-free TOL grammar -/

namespace CSLibExtTest.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammarNPComplete

open MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar

example : ∃ G : TOLGrammar, WellFormed G ∧ EpsilonFree G ∧
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete (membershipDec G) :=
  exists_tolGrammar_membership_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : ∃ G : TOLGrammar, WellFormed G ∧ EpsilonFree G ∧
    Cslib.Complexity.NPComplete (membershipDec G) :=
  exists_tolGrammar_membership_npComplete

-- Membership in NP and NP-hardness, for the same grammar.
example : ∃ G : TOLGrammar,
    membershipDec G ∈ Cslib.Complexity.NP ∧ Cslib.Complexity.NPHard (membershipDec G) := by
  obtain ⟨G, -, -, h⟩ := exists_tolGrammar_membership_npComplete
  exact ⟨G, h.1, h.2⟩

-- SAT reduces to membership for that grammar through NP-hardness.
example : ∃ G : TOLGrammar,
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (membershipDec G) := by
  obtain ⟨G, -, -, h⟩ := exists_tolGrammar_membership_npComplete
  exact ⟨G, h.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP⟩

end CSLibExtTest.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammarNPComplete
