/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B000b101

/-!
# Tests for signed inversion sequences in class C16

The generating-function identity determines the length-four count, which is transported
across the Wilf-equivalence.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C16).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B000b101

open MetaMathlibExt PowerSeries

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨if b then .eq else .lt, true, false⟩,
    ⟨if b then .lt else .eq, false, true⟩, ⟨.lt, false, false⟩}

example : signedInvAvoidCount (patterns true) 4 = 17 ∧
    signedInvAvoidCount (patterns false) 4 = 17 := by
  obtain ⟨hc, hgf⟩ := signedInvSeq_wilf_and_gf_b0b1_b00_0b1_01
  change signedInvAvoidCount (patterns true) = signedInvAvoidCount (patterns false) at hc
  let F := signedInvAvoidGF (patterns true)
  have h : F - 5 * (X * F) + 8 * (X * (X * F)) - 5 * (X * (X * (X * F))) +
      X * (X * (X * (X * F))) = 1 - 3 * X + 2 * X ^ 2 - X ^ 3 := by
    calc
      _ = ((1 - X) ^ 2 * (1 - 3 * X + X ^ 2)) * F := by ring
      _ = _ := hgf
  have h₂ := congrArg (coeff (R := ℚ) 2) h
  have h₃ := congrArg (coeff (R := ℚ) 3) h
  have h₄ := congrArg (coeff (R := ℚ) 4) h
  norm_num [map_add, map_sub, coeff_ofNat_mul, coeff_succ_X_mul, coeff_zero_X_mul,
    F, coeff_signedInvAvoidGF, signedInvAvoidCount_zero, signedInvAvoidCount_one,
    coeff_one, coeff_X, coeff_X_pow] at h₂ h₃ h₄
  have hcount : (signedInvAvoidCount (patterns true) 4 : ℚ) = 17 := by linarith
  rw [← hc, and_self]
  exact_mod_cast hcount

end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B000b101
end MathlibExtTest.Combinatorics.Enumerative
