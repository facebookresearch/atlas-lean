/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b0B00B0101

/-!
# Tests for signed inversion sequences in class C2

We test the Wilf-equivalence, its coefficient formula, and words distinguishing the two
classes in Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C2).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b0B00B0101

open MetaMathlibExt PowerSeries

private abbrev leftPatterns : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩, ⟨.lt, false, false⟩}

private abbrev rightPatterns : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩, ⟨.lt, false, false⟩}

example : signedInvAvoidCount leftPatterns 3 = signedInvAvoidCount rightPatterns 3 :=
  congrFun signedInvSeq_wilf_and_gf_b0b0_b00_b01_01.1 3

example :
    (signedInvAvoidCount rightPatterns 4 : ℚ) =
      coeff 4 (1 + 2 * ∑ k ∈ Finset.Icc 1 (4 : ℕ),
        X ^ k * ∏ i ∈ Finset.Icc 1 k, (1 - (i : ℚ⟦X⟧) * X)⁻¹) := by
  rw [← congrFun signedInvSeq_wilf_and_gf_b0b0_b00_b01_01.1 4]
  simpa only [coeff_signedInvAvoidGF] using signedInvSeq_wilf_and_gf_b0b0_b00_b01_01.2 4

private def lastZeroBar (i : Fin 3) : ℕ × Bool :=
  if i.val = 2 then (1, true) else (0, i.val = 1)

private def firstZeroBar (i : Fin 3) : ℕ × Bool :=
  if i.val = 2 then (1, true) else (0, i.val = 0)

example :
    (∀ i, (lastZeroBar i).1 ≤ i.val) ∧
      (∀ p ∈ leftPatterns, ¬ SignedInvSeqContains lastZeroBar p) ∧
      SignedInvSeqContains lastZeroBar ⟨.eq, false, true⟩ := by
  simp only [SignedInvSeqContains]
  decide

example :
    (∀ i, (firstZeroBar i).1 ≤ i.val) ∧
      (∀ p ∈ rightPatterns, ¬ SignedInvSeqContains firstZeroBar p) ∧
      SignedInvSeqContains firstZeroBar ⟨.eq, true, false⟩ := by
  simp only [SignedInvSeqContains]
  decide

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b0B00B0101
