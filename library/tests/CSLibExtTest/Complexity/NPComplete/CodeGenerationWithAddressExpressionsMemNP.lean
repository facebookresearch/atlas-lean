/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsMemNP
import Mathlib.Tactic.FinCases

/-!
# CODE GENERATION WITH ADDRESS EXPRESSIONS NP membership tests

The tests decide a yes-instance whose instructions all fit in one byte, a yes-instance that needs
a two-byte instruction, a no-instance, and the first yes-instance with its bound `C` written as a
noncanonical binary payload. They extract the verifier that NP membership provides: it accepts a
certificate within the length bound on both encodings of the first yes-instance and rejects every
certificate within the bound on the no-instance. The extraction of the verifier follows the one of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.CodeGenerationWithAddressExpressionsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions

-- `g(I₁) = I₂` and `g(I₂)` is the constant `1`, with `B = C = M = 2`: at the addresses `1` and
-- `2`, the spans `1 - 2` and `2 - 1` lie strictly between `-2` and `2`.
private def near : CodeGenerationWithAddressExpressionsInstance :=
  ([(0, 1, 0), (3, 0, 1)], 2, 2, 2)

private theorem near_feasible :
    WellFormed near ∧ CodeGenerationWithAddressExpressionsFeasible near := by
  refine ⟨by unfold WellFormed IsAddressExpr near; decide, fun x => x.1 + 1, by decide, by decide,
    by decide, fun x => Or.inl ?_⟩
  fin_cases x <;> decide

private theorem near_accepted :
    codeGenerationWithAddressExpressionsDec (bitEncode near) = true := by
  simpa [codeGenerationWithAddressExpressionsDec, bitDecode_bitEncode] using near_feasible

-- `near` with the bound `C = 2` written as the noncanonical payload `[false]`, whose missing most
-- significant bit is read as one.
private def nearRaw : List Bool :=
  delimit (bitEncode ([(0, 1, 0), (3, 0, 1)] : List (ℕ × ℕ × ℕ))) ++
    (delimit (bitEncode (2 : ℕ)) ++ (delimit [false] ++ bitEncode (2 : ℕ)))

private theorem nearRaw_decode :
    bitDecode (α := CodeGenerationWithAddressExpressionsInstance) nearRaw = some near :=
  rfl

private theorem nearRaw_accepted : codeGenerationWithAddressExpressionsDec nearRaw = true := by
  simpa [codeGenerationWithAddressExpressionsDec, nearRaw_decode] using near_feasible

example : nearRaw ≠ bitEncode near := by decide

-- One instruction naming the constant `9`, with `B = C = 1` and `M = 2`: the span `1 - 9` is
-- too long for one byte, and the second byte of a two-byte instruction fits at address `2`.
private def far : CodeGenerationWithAddressExpressionsInstance := ([(3, 0, 9)], 1, 1, 2)

example : codeGenerationWithAddressExpressionsDec (bitEncode far) = true := by
  have h : WellFormed far ∧ CodeGenerationWithAddressExpressionsFeasible far := by
    refine ⟨by unfold WellFormed IsAddressExpr far; decide, fun _ => 1, by decide, by decide,
      by decide, fun _ => Or.inr ⟨by simp [far], ?_⟩⟩
    rintro ⟨y, hy⟩
    simp at hy
  simpa [codeGenerationWithAddressExpressionsDec, bitDecode_bitEncode] using h

-- `far` with `M = 1`: the address `1` is the only one, and it leaves no room for a second byte.
private def tight : CodeGenerationWithAddressExpressionsInstance := ([(3, 0, 9)], 1, 1, 1)

private theorem tight_rejected :
    codeGenerationWithAddressExpressionsDec (bitEncode tight) = false := by
  rw [Bool.eq_false_iff, ne_eq, codeGenerationWithAddressExpressionsDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, not_and]
  intro _ ⟨f, hb, _, _, h⟩
  have h₀ : f ⟨0, by decide⟩ = 1 := le_antisymm (hb _).2 (hb _).1
  have hv : addressValue tight.1 f ⟨0, by decide⟩ = 9 := rfl
  rcases h ⟨0, by decide⟩ with h₁ | h₁
  · rw [hv, h₀] at h₁
    exact absurd h₁.1 (by decide)
  · rw [h₀] at h₁
    exact absurd h₁.1 (by decide)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode near).length ∧ R (bitEncode near, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval nearRaw.length ∧ R (nearRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode tight).length →
      R (bitEncode tight, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := codeGenerationWithAddressExpressions_mem_NP
  refine ⟨p, R, hR, (h _).mp near_accepted, (h _).mp nearRaw_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode tight, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [tight_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.CodeGenerationWithAddressExpressionsMemNP
