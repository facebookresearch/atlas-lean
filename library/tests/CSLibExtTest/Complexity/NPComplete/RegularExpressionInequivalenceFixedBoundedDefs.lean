/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegularExpressionInequivalenceFixedBoundedDefs

namespace MetaMathlibExt.Complexity.NPComplete.RegularExpressionInequivalenceFixedBounded

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (m : ℕ) (E₂ : RegularExpression ℕ) (i : RegularExpressionInequivalenceFixedBoundedInstance) :
    regularExpressionInequivalenceFixedBoundedDec m E₂ (bitEncode i) = true ↔
      WellFormed m i ∧ RegularExpressionInequivalenceFixedBoundedFeasible E₂ i := by
  simp [regularExpressionInequivalenceFixedBoundedDec, bitDecode_bitEncode]

/-- The postfix tokens push letters and combine the top of the stack; a parse must leave exactly
one expression. -/
example :
    parse [(2, 0), (2, 1), (3, 0)] = some (.char 0 + .char 1) ∧ parse [(4, 0)] = none ∧
      parse [(0, 0), (0, 0)] = none := by
  refine ⟨rfl, rfl, rfl⟩

/-- `[0]` is matched by the letter `0` and not by the empty expression, so the two differ. -/
private theorem char_ne_zero :
    (RegularExpression.char 0 : RegularExpression ℕ).matches' ≠
      (0 : RegularExpression ℕ).matches' := by
  intro h
  have : [0] ∈ (RegularExpression.char 0 : RegularExpression ℕ).matches' := by simp
  rw [h, RegularExpression.matches'_zero] at this
  exact this

/-- Against the fixed empty expression, the letter `0` is inequivalent. -/
example :
    regularExpressionInequivalenceFixedBoundedDec 1 0
        (bitEncode ([(2, 0)] : RegularExpressionInequivalenceFixedBoundedInstance)) = true :=
  (dec_bitEncode _ _ _).2 ⟨⟨.char 0, rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    .char 0, rfl, char_ne_zero⟩

/-- Against the fixed empty expression, the empty expression is equivalent. -/
example :
    WellFormed 1 ([(0, 0)] : RegularExpressionInequivalenceFixedBoundedInstance) ∧
      regularExpressionInequivalenceFixedBoundedDec 1 0
        (bitEncode ([(0, 0)] : RegularExpressionInequivalenceFixedBoundedInstance)) = false := by
  have hf : ¬ RegularExpressionInequivalenceFixedBoundedFeasible 0
      ([(0, 0)] : RegularExpressionInequivalenceFixedBoundedInstance) := by
    rintro ⟨E₁, h₁, hne⟩
    exact hne (by rw [← Option.some.inj h₁])
  exact ⟨⟨0, rfl, by simp [Cslib.Language.KleeneConverse.regexLetters]⟩,
    by simp [regularExpressionInequivalenceFixedBoundedDec, bitDecode_bitEncode, hf]⟩

/-- A letter outside the alphabet is malformed, although the expression differs from the empty
one. -/
example :
    regularExpressionInequivalenceFixedBoundedDec 1 0
        (bitEncode ([(2, 5)] : RegularExpressionInequivalenceFixedBoundedInstance)) = false := by
  have hw : ¬ WellFormed 1 ([(2, 5)] : RegularExpressionInequivalenceFixedBoundedInstance) := by
    rintro ⟨E₁, h₁, hl⟩
    have hp : parse [(2, 5)] = some (.char 5) := rfl
    rw [hp] at h₁
    cases h₁
    have := hl 5 (by simp [Cslib.Language.KleeneConverse.regexLetters])
    omega
  simp [regularExpressionInequivalenceFixedBoundedDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example (m : ℕ) (E₂ : RegularExpression ℕ) : regularExpressionInequivalenceFixedBoundedDec m E₂ [true] = false := by
  have h : bitDecode (α := RegularExpressionInequivalenceFixedBoundedInstance) [true] = none := rfl
  simp [regularExpressionInequivalenceFixedBoundedDec, h]

end MetaMathlibExt.Complexity.NPComplete.RegularExpressionInequivalenceFixedBounded
