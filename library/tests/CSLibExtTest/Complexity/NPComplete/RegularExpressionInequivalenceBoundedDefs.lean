/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegularExpressionInequivalenceBoundedDefs

namespace MetaMathlibExt.Complexity.NPComplete.RegularExpressionInequivalenceBounded

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RegularExpressionInequivalenceBoundedInstance) :
    regularExpressionInequivalenceBoundedDec (bitEncode i) = true ↔ WellFormed i ∧ RegularExpressionInequivalenceBoundedFeasible i := by
  simp [regularExpressionInequivalenceBoundedDec, bitDecode_bitEncode]

/-- The postfix tokens push `0`, `1` and letters and combine the top of the stack; a parse must
leave exactly one expression. -/
example :
    parse [(2, 0), (2, 1), (4, 0)] = some (.char 0 * .char 1) ∧
      parse [(2, 0), (5, 0), (1, 0), (3, 0)] = some ((RegularExpression.char 0).star + 1) ∧
      parse [] = none ∧ parse [(3, 0)] = none ∧ parse [(2, 0), (2, 1)] = none ∧
      parse [(6, 0)] = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ExprOver` bounds the letters of the parsed expression by the alphabet size. -/
example : ExprOver 1 [(2, 0)] (.char 0) ∧ ¬ ExprOver 1 [(2, 1)] (.char 1) := by
  refine ⟨⟨rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩, fun h => ?_⟩
  have := h.2 1 (by simp [Cslib.Language.KleeneConverse.regexLetters])
  omega

/-- The empty language is bounded. -/
private theorem isBounded_zero : IsBounded (0 : RegularExpression ℕ).matches' :=
  ⟨[], by simp⟩

/-- `[0]` is matched by the letter `0` and not by the empty expression, so the two differ. -/
private theorem char_ne_zero :
    (RegularExpression.char 0 : RegularExpression ℕ).matches' ≠
      (0 : RegularExpression ℕ).matches' := by
  intro h
  have : [0] ∈ (RegularExpression.char 0 : RegularExpression ℕ).matches' := by simp
  rw [h, RegularExpression.matches'_zero] at this
  exact this

/-- The letter `0` and the empty expression are inequivalent; the empty language is bounded. -/
example :
    regularExpressionInequivalenceBoundedDec
        (bitEncode ((1, [(2, 0)], [(0, 0)]) : RegularExpressionInequivalenceBoundedInstance)) =
      true :=
  (dec_bitEncode _).2 ⟨⟨.char 0, 0, ⟨rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    ⟨rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩, Or.inr isBounded_zero⟩,
    .char 0, 0, rfl, rfl, char_ne_zero⟩

/-- An expression is equivalent to itself. -/
example :
    WellFormed ((1, [(0, 0)], [(0, 0)]) : RegularExpressionInequivalenceBoundedInstance) ∧
      regularExpressionInequivalenceBoundedDec
        (bitEncode ((1, [(0, 0)], [(0, 0)]) : RegularExpressionInequivalenceBoundedInstance)) =
        false := by
  have hf : ¬ RegularExpressionInequivalenceBoundedFeasible
      ((1, [(0, 0)], [(0, 0)]) : RegularExpressionInequivalenceBoundedInstance) := by
    rintro ⟨E₁, E₂, h₁, h₂, hne⟩
    exact hne (by rw [← Option.some.inj h₁, ← Option.some.inj h₂])
  exact ⟨⟨0, 0, ⟨rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    ⟨rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩, Or.inl isBounded_zero⟩,
    by simp [regularExpressionInequivalenceBoundedDec, bitDecode_bitEncode, hf]⟩

/-- A letter outside the alphabet is malformed, although the expressions are inequivalent. -/
example :
    regularExpressionInequivalenceBoundedDec
        (bitEncode ((1, [(2, 5)], [(0, 0)]) : RegularExpressionInequivalenceBoundedInstance)) =
      false := by
  have hw :
      ¬ WellFormed ((1, [(2, 5)], [(0, 0)]) : RegularExpressionInequivalenceBoundedInstance) := by
    rintro ⟨E₁, E₂, ⟨h₁, hl⟩, -, -⟩
    have hp : parse [(2, 5)] = some (.char 5) := rfl
    rw [hp] at h₁
    cases h₁
    have := hl 5 (by simp [Cslib.Language.KleeneConverse.regexLetters])
    omega
  simp [regularExpressionInequivalenceBoundedDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : regularExpressionInequivalenceBoundedDec [true] = false := by
  have h : bitDecode (α := RegularExpressionInequivalenceBoundedInstance) [true] = none := rfl
  simp [regularExpressionInequivalenceBoundedDec, h]

end MetaMathlibExt.Complexity.NPComplete.RegularExpressionInequivalenceBounded
