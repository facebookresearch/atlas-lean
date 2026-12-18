/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegularExpressionInequivalenceUnaryDefs

namespace MetaMathlibExt.Complexity.NPComplete.RegularExpressionInequivalenceUnary

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RegularExpressionInequivalenceUnaryInstance) :
    regularExpressionInequivalenceUnaryDec (bitEncode i) = true ↔ WellFormed i ∧ RegularExpressionInequivalenceUnaryFeasible i := by
  simp [regularExpressionInequivalenceUnaryDec, bitDecode_bitEncode]

/-- The postfix tokens push letters and combine the top of the stack. -/
example : parse [(2, 0), (5, 0)] = some (RegularExpression.char 0).star ∧ parse [(5, 0)] = none :=
  ⟨rfl, rfl⟩

/-- `[0]` is matched by the letter `0` and not by the empty expression, so the two differ. -/
private theorem char_ne_zero :
    (RegularExpression.char 0 : RegularExpression ℕ).matches' ≠
      (0 : RegularExpression ℕ).matches' := by
  intro h
  have : [0] ∈ (RegularExpression.char 0 : RegularExpression ℕ).matches' := by simp
  rw [h, RegularExpression.matches'_zero] at this
  exact this

/-- Over the alphabet `{0}`, the letter `0` and the empty expression are inequivalent. -/
example :
    regularExpressionInequivalenceUnaryDec
        (bitEncode ((1, [(2, 0)], [(0, 0)]) : RegularExpressionInequivalenceUnaryInstance)) =
      true :=
  (dec_bitEncode _).2 ⟨⟨.char 0, 0, ⟨rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    ⟨rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩, rfl⟩,
    .char 0, 0, rfl, rfl, char_ne_zero⟩

/-- An expression is equivalent to itself. -/
example :
    WellFormed ((1, [(2, 0)], [(2, 0)]) : RegularExpressionInequivalenceUnaryInstance) ∧
      regularExpressionInequivalenceUnaryDec
        (bitEncode ((1, [(2, 0)], [(2, 0)]) : RegularExpressionInequivalenceUnaryInstance)) =
        false := by
  have hf : ¬ RegularExpressionInequivalenceUnaryFeasible
      ((1, [(2, 0)], [(2, 0)]) : RegularExpressionInequivalenceUnaryInstance) := by
    rintro ⟨E₁, E₂, h₁, h₂, hne⟩
    exact hne (by rw [← Option.some.inj h₁, ← Option.some.inj h₂])
  exact ⟨⟨.char 0, .char 0, ⟨rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    ⟨rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩, rfl⟩,
    by simp [regularExpressionInequivalenceUnaryDec, bitDecode_bitEncode, hf]⟩

/-- A two-letter alphabet is malformed here, although the expressions are inequivalent. -/
example :
    RegularExpressionInequivalenceUnaryFeasible
        ((2, [(2, 0)], [(0, 0)]) : RegularExpressionInequivalenceUnaryInstance) ∧
      regularExpressionInequivalenceUnaryDec
        (bitEncode ((2, [(2, 0)], [(0, 0)]) : RegularExpressionInequivalenceUnaryInstance)) =
        false := by
  have hw : ¬ WellFormed ((2, [(2, 0)], [(0, 0)]) : RegularExpressionInequivalenceUnaryInstance) :=
    fun ⟨_, _, _, _, h⟩ => absurd h (by decide)
  exact ⟨⟨.char 0, 0, rfl, rfl, char_ne_zero⟩,
    by simp [regularExpressionInequivalenceUnaryDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : regularExpressionInequivalenceUnaryDec [true] = false := by
  have h : bitDecode (α := RegularExpressionInequivalenceUnaryInstance) [true] = none := rfl
  simp [regularExpressionInequivalenceUnaryDec, h]

end MetaMathlibExt.Complexity.NPComplete.RegularExpressionInequivalenceUnary
