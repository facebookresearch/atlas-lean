/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RelativePositionBinaryWordsLetterPositionDiffIsomorphicIffFibonacci
import MathlibExt.Combinatorics.Words.FibonacciDeletion

/-!
# Tests for injective gap codings

The Fibonacci word and its reflection have injective gap codings. For words with such codings
and both letters occurring infinitely often, the initial letter determines the sign of every
relative position.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 49
(`jis-2025-25.1.5-cor-49`).
-/

namespace MathlibExtTest.Combinatorics
namespace RelativePositionBinaryWordsLetterPositionDiffIsomorphicIffFibonacci

open MetaMathlibExt

example (hw : BothLettersInfinite (fun i => !fibInf i)) :
    let w := (fun i => !fibInf i)
  ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
    ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
        letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1)) := by
  exact (letterPosition_diff_isomorphic_iff_fibonacci hw).2 (Or.inl rfl)

example (hw : BothLettersInfinite fibInf) :
    let w := fibInf
  ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
    ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
        letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1)) := by
  exact (letterPosition_diff_isomorphic_iff_fibonacci hw).2 (Or.inr rfl)

example {w : ℕ → Bool} (hw : BothLettersInfinite w) (h₀ : w 0 = true)
    (h : ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
      ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1)))
    (n : ℕ) (hn : 1 ≤ n) : relativePosition w n = n := by
  rcases (letterPosition_diff_isomorphic_iff_fibonacci hw).1 h with rfl | rfl
  · exact fibonacciWord_letterPosition_diff.2.2 n hn
  · have hf : fibInf 0 = false := by decide
    simp [hf] at h₀

example {w : ℕ → Bool} (hw : BothLettersInfinite w) (h₀ : w 0 = false)
    (h : ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
      ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1)))
    (n : ℕ) (hn : 1 ≤ n) : relativePosition w n = -(n : ℤ) := by
  rcases (letterPosition_diff_isomorphic_iff_fibonacci hw).1 h with rfl | rfl
  · have hf : (!fibInf 0) = true := by decide
    simp [hf] at h₀
  · have hr := fibonacciWord_letterPosition_diff.2.2 n hn
    change (↑(letterPosition (fun i => !fibInf i) (!true) n) : ℤ) -
      ↑(letterPosition (fun i => !fibInf i) (!false) n) = n at hr
    simp only [letterPosition, Bool.not_inj_iff] at hr
    simp only [relativePosition, letterPosition]
    omega

end RelativePositionBinaryWordsLetterPositionDiffIsomorphicIffFibonacci
end MathlibExtTest.Combinatorics
