/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0b000

/-!
# Tests for signed inversion sequences in class C30

The generating-function identity determines the length-four count, which is transported
through all four Wilf-equivalences.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C30).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0b000

open MetaMathlibExt PowerSeries

private abbrev B₁ : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, false, false⟩}

private abbrev B₂ : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, false⟩}

private abbrev B₃ : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, false⟩}

private abbrev B₄ : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}

private abbrev B₅ : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, false⟩, ⟨.gt, false, true⟩}

example : signedInvAvoidCount B₁ 4 = 27 ∧ signedInvAvoidCount B₂ 4 = 27 ∧
    signedInvAvoidCount B₃ 4 = 27 ∧ signedInvAvoidCount B₄ 4 = 27 ∧
    signedInvAvoidCount B₅ 4 = 27 := by
  obtain ⟨h₁₂, h₂₃, h₃₄, h₄₅, hgf⟩ := signedInvSeq_wilf_and_gf_b1b0_b0b1_b0b0_00
  change signedInvAvoidCount B₁ = signedInvAvoidCount B₂ at h₁₂
  change signedInvAvoidCount B₂ = signedInvAvoidCount B₃ at h₂₃
  change signedInvAvoidCount B₃ = signedInvAvoidCount B₄ at h₃₄
  change signedInvAvoidCount B₄ = signedInvAvoidCount B₅ at h₄₅
  let F := signedInvAvoidGF B₁
  have h : F - 4 * (X * F) + 5 * (X * (X * F)) - 2 * (X * (X * (X * F))) =
      1 - 2 * X + 2 * X ^ 2 := by
    calc
      _ = ((1 - X) ^ 2 * (1 - 2 * X)) * F := by ring
      _ = _ := hgf
  have h₂ := congrArg (coeff (R := ℚ) 2) h
  have h₃ := congrArg (coeff (R := ℚ) 3) h
  have h₄ := congrArg (coeff (R := ℚ) 4) h
  norm_num [map_add, map_sub, coeff_ofNat_mul, coeff_succ_X_mul, coeff_zero_X_mul,
    F, coeff_signedInvAvoidGF, signedInvAvoidCount_zero, signedInvAvoidCount_one,
    coeff_one, coeff_X, coeff_X_pow] at h₂ h₃ h₄
  have hc : (signedInvAvoidCount B₁ 4 : ℚ) = 27 := by linarith
  have hn : signedInvAvoidCount B₁ 4 = 27 := by exact_mod_cast hc
  rw [← h₄₅, ← h₃₄, ← h₂₃, ← h₁₂]
  exact ⟨hn, hn, hn, hn, hn⟩

end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0b000
end MathlibExtTest.Combinatorics.Enumerative
