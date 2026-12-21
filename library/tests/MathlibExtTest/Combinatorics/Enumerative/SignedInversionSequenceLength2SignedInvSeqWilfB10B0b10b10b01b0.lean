/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB10B0b10b10b01b0

/-! # Tests for the seven Wilf-equivalent sets of five signed patterns -/

namespace MetaMathlibExt.signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.Tests

private abbrev B₁ : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, true⟩,
    ⟨.gt, false, true⟩}

private abbrev B₂ : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, true⟩,
    ⟨.gt, false, true⟩}

private abbrev B₃ : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩,
    ⟨.eq, false, true⟩}

private abbrev B₄ : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, true⟩,
    ⟨.gt, false, true⟩}

private abbrev B₅ : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
    ⟨.gt, false, true⟩}

private abbrev B₆ : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
    ⟨.gt, false, true⟩}

private abbrev B₇ : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩,
    ⟨.lt, true, false⟩}

-- Each conjunct, evaluated at a length where the classes are non-trivial.
example : signedInvAvoidCount B₁ 4 = signedInvAvoidCount B₂ 4 :=
  congrFun signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.1 4

example : signedInvAvoidCount B₂ 4 = signedInvAvoidCount B₃ 4 :=
  congrFun signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.2.1 4

example : signedInvAvoidCount B₃ 4 = signedInvAvoidCount B₄ 4 :=
  congrFun signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.2.2.1 4

example : signedInvAvoidCount B₄ 4 = signedInvAvoidCount B₅ 4 :=
  congrFun signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.2.2.2.1 4

example : signedInvAvoidCount B₅ 4 = signedInvAvoidCount B₆ 4 :=
  congrFun signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.2.2.2.2.1 4

example : signedInvAvoidCount B₆ 4 = signedInvAvoidCount B₇ 4 :=
  congrFun signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.2.2.2.2.2 4

-- Chaining the conjuncts: the first and last sets are Wilf-equivalent.
example : signedInvAvoidCount B₁ = signedInvAvoidCount B₇ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

-- Combined with the length-one count, every class has two avoiders of length one.
example : signedInvAvoidCount B₇ 1 = 2 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0
  rw [← h₆, ← h₅, ← h₄, ← h₃, ← h₂, ← h₁, signedInvAvoidCount_one]

end MetaMathlibExt.signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0.Tests
