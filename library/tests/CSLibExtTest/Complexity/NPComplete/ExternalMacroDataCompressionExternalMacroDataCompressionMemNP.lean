/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ExternalMacroDataCompressionExternalMacroDataCompressionMemNP

/-!
# Tests for `externalMacroDataCompression_mem_NP`

The string `s = 010101` over `{0, 1}` with pointer cost `1` compresses within the bound `5 < |s|`:
the dictionary `D = 01` and the compressed string `C = p₁p₁p₁` cost `2 + 3 = 5`. The tests check
this yes-instance by hand, extract a short accepted certificate from the NP membership, and check
that an instance with pointer cost `0` is rejected by every certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExternalMacroDataCompressionMemNP

open MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression
open MetaMathlibExt.BitstringEncoding

/-- The yes-instance: `Σ = {0, 1}`, `s = 010101`, `h = 1`, `B = 5`. -/
abbrev yesInstance : ExternalMacroDataCompressionInstance := (2, [0, 1, 0, 1, 0, 1], 1, 5)

/-- A malformed instance: the pointer cost `h = 0` is not positive. -/
abbrev zeroCostInstance : ExternalMacroDataCompressionInstance := (2, [0, 1], 0, 5)

/-- The dictionary `01`. -/
abbrev dict : List MacroSymbol := [.inl 0, .inl 1]

/-- `C = p₁p₁p₁` expands to `s = 010101` when `p₁` points to the dictionary `01`. -/
theorem yes_derivation :
    Relation.ReflTransGen (ReplaceStep fun _ => dict) [.inr 0, .inr 0, .inr 0]
      ([0, 1, 0, 1, 0, 1].map Sum.inl) :=
  .head ⟨[], [.inr 0, .inr 0], 0, rfl, rfl⟩ <|
    .head ⟨[.inl 0, .inl 1], [.inr 0], 0, rfl, rfl⟩ <|
      .head ⟨[.inl 0, .inl 1, .inl 0, .inl 1], [], 0, rfl, rfl⟩ .refl

/-- The yes-instance compresses with a cost below the length of `s`. -/
theorem yes_feasible : ExternalMacroDataCompressionFeasible yesInstance :=
  ⟨dict, [.inr 0, .inr 0, .inr 0], by simp [IsOver], by simp [IsOver], by decide,
    fun _ => dict, fun _ _ => List.infix_refl _, yes_derivation⟩

theorem yes_wellFormed : WellFormed yesInstance := by
  unfold WellFormed
  decide

theorem yes_accepted : externalMacroDataCompressionDec (bitEncode yesInstance) = true := by
  unfold externalMacroDataCompressionDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  exact ⟨yes_wellFormed, yes_feasible⟩

theorem zeroCost_rejected :
    externalMacroDataCompressionDec (bitEncode zeroCostInstance) = false := by
  unfold externalMacroDataCompressionDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_false_iff_not]
  rintro ⟨⟨_, h0, _⟩, _⟩
  exact absurd h0 (by decide)

/-- The theorem under test. -/
example : externalMacroDataCompressionDec ∈ Cslib.Complexity.NP :=
  externalMacroDataCompression_mem_NP

/-- NP membership yields a polynomial-time verifier that accepts a polynomially short
certificate for the yes-instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInstance).length ∧
      R (bitEncode yesInstance, w) = true := by
  obtain ⟨p, R, hR, hx⟩ := externalMacroDataCompression_mem_NP
  exact ⟨p, R, hR, (hx _).mp yes_accepted⟩

/-- The same verifier rejects every short certificate for the malformed instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode zeroCostInstance).length →
      R (bitEncode zeroCostInstance, w) = false := by
  obtain ⟨p, R, hR, hx⟩ := externalMacroDataCompression_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  cases hw' : R (bitEncode zeroCostInstance, w) with
  | false => rfl
  | true =>
    have := (hx _).mpr ⟨w, hw, hw'⟩
    rw [zeroCost_rejected] at this
    cases this

end CSLibExtTest.Complexity.NPComplete.ExternalMacroDataCompressionMemNP
