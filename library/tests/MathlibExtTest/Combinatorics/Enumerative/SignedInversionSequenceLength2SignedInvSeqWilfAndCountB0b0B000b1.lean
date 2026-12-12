/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndCountB0b0B000b1

/-! # Tests for the signed inversion sequence Wilf-equivalence and count of Lemma 2 -/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndCountB0b0B000b1

open MetaMathlibExt

private abbrev leftPatterns : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩}

private abbrev rightPatterns : Finset SignedPattern2 :=
  {⟨.eq, true, false⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩}

example : signedInvAvoidCount leftPatterns 0 = 1 := by
  rw [signedInvSeq_wilf_and_count_b0b0_b00_0b1.2]
  decide

example : signedInvAvoidCount leftPatterns 3 = 15 ∧ signedInvAvoidCount rightPatterns 3 = 15 := by
  have h : signedInvAvoidCount leftPatterns 3 = 15 := by
    rw [signedInvSeq_wilf_and_count_b0b0_b00_0b1.2]
    decide
  exact ⟨h, (congrFun signedInvSeq_wilf_and_count_b0b0_b00_0b1.1 3).symm.trans h⟩

-- The word `0̄0̄` contains `0̄0̄` but avoids every pattern of `C`.
example :
    let e : Fin 2 → ℕ × Bool := ![(0, true), (0, true)]
    (∀ p ∈ rightPatterns, ¬ SignedInvSeqContains e p) ∧
      SignedInvSeqContains e ⟨.eq, true, true⟩ := by
  unfold SignedInvSeqContains
  decide

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndCountB0b0B000b1
