/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B010b1

/-! # Tests for signed inversion sequences avoiding {bar1bar0, bar0bar1, bar01, 0bar1} -/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B010b1

open Nat PowerSeries

private abbrev patternsB : Finset MetaMathlibExt.SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩}

private abbrev patternsC : Finset MetaMathlibExt.SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩}

-- Five of the eight length-two words avoid each set, and fourteen length-three
-- words avoid the first set. Extract these coefficients from the generating
-- function equation and transport one across the Wilf-equivalence.
example : MetaMathlibExt.signedInvAvoidCount patternsB 2 = 5 ∧
    MetaMathlibExt.signedInvAvoidCount patternsC 2 = 5 ∧
    MetaMathlibExt.signedInvAvoidCount patternsB 3 = 14 := by
  obtain ⟨hc, hgf⟩ := MetaMathlibExt.signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1
  change MetaMathlibExt.signedInvAvoidCount patternsB =
    MetaMathlibExt.signedInvAvoidCount patternsC at hc
  let F := MetaMathlibExt.signedInvAvoidGF patternsB
  let G : ℚ⟦X⟧ := PowerSeries.mk fun j => (j ! : ℚ)
  have h : F - X * F - X * F = G - X * G := by
    calc
      _ = (1 - 2 * X) * F := by ring
      _ = (1 - X) * G := hgf
      _ = _ := by ring
  have hf1 : (1 ! : ℕ) = 1 := by decide
  have hf2 : (2 ! : ℕ) = 2 := by decide
  have hf3 : (3 ! : ℕ) = 6 := by decide
  have h₂ := congrArg (coeff (R := ℚ) 2) h
  have h₃ := congrArg (coeff (R := ℚ) 3) h
  norm_num [map_sub, coeff_succ_X_mul, F, G, MetaMathlibExt.coeff_signedInvAvoidGF,
    MetaMathlibExt.signedInvAvoidCount_zero, MetaMathlibExt.signedInvAvoidCount_one,
    coeff_mk, hf1, hf2, hf3] at h₂ h₃
  have ha2 : (MetaMathlibExt.signedInvAvoidCount patternsB 2 : ℚ) = 5 := by linarith
  have ha3 : (MetaMathlibExt.signedInvAvoidCount patternsB 3 : ℚ) = 14 := by linarith
  have ha2n : MetaMathlibExt.signedInvAvoidCount patternsB 2 = 5 := by exact_mod_cast ha2
  have ha3n : MetaMathlibExt.signedInvAvoidCount patternsB 3 = 14 := by exact_mod_cast ha3
  refine ⟨ha2n, ?_, ha3n⟩
  rw [← hc]
  exact ha2n

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B010b1
