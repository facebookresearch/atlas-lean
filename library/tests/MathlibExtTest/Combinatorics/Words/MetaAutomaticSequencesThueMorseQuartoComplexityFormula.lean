/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityFormula
import Mathlib.Tactic.NormNum.NatLog

/-!
# Tests for the Thue–Morse Quarto complexity formulas

These examples cover the four complexity branches, the right-special difference identity,
and each right-special count, including the dyadic transition endpoints.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 33 (`jis-2026-26.4.1-prop-33`).
-/

namespace MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityFormula

open MetaMathlibExt

example : (wordFactorComplexity thueMorseQuarto 32 : ℤ) = 102 := by
  have h := (thueMorseQuarto_complexity_formula 32 (by decide)).1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 40 : ℤ) = 132 := by
  have h := (thueMorseQuarto_complexity_formula 40 (by decide)).2.1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 52 : ℤ) = 177 := by
  have h := (thueMorseQuarto_complexity_formula 52 (by decide)).2.2.1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 60 : ℤ) = 198 := by
  have h := (thueMorseQuarto_complexity_formula 60 (by decide)).2.2.2.1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 48 : ℤ) = 164 := by
  have h := (thueMorseQuarto_complexity_formula 48 (by decide)).2.1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 49 : ℤ) = 168 := by
  have h := (thueMorseQuarto_complexity_formula 49 (by decide)).2.2.1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 56 : ℤ) = 189 := by
  have h := (thueMorseQuarto_complexity_formula 56 (by decide)).2.2.1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 57 : ℤ) = 192 := by
  have h := (thueMorseQuarto_complexity_formula 57 (by decide)).2.2.2.1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 63 : ℤ) = 204 := by
  have h := (thueMorseQuarto_complexity_formula 63 (by decide)).2.2.2.1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 64 : ℤ) = 206 := by
  have h := (thueMorseQuarto_complexity_formula 64 (by decide)).1 (by norm_num)
  norm_num at h
  exact h

example : (wordFactorComplexity thueMorseQuarto 16 : ℤ) = 50 := by
  have h := (thueMorseQuarto_complexity_formula 16 (by decide)).1 (by norm_num)
  norm_num at h
  exact h

example : ((rightSpecialFactors thueMorseQuarto 40).ncard : ℤ) =
    wordFactorComplexity thueMorseQuarto 41 - wordFactorComplexity thueMorseQuarto 40 :=
  (thueMorseQuarto_complexity_formula 40 (by decide)).2.2.2.2.1

example : (rightSpecialFactors thueMorseQuarto 40).ncard = 4 := by
  exact (thueMorseQuarto_complexity_formula 40 (by decide)).2.2.2.2.2.1 (by norm_num)

example : (rightSpecialFactors thueMorseQuarto 52).ncard = 3 := by
  exact (thueMorseQuarto_complexity_formula 52 (by decide)).2.2.2.2.2.2.1 (by norm_num)

example : (rightSpecialFactors thueMorseQuarto 60).ncard = 2 := by
  exact (thueMorseQuarto_complexity_formula 60 (by decide)).2.2.2.2.2.2.2 (by norm_num)

example : (rightSpecialFactors thueMorseQuarto 48).ncard = 4 := by
  exact (thueMorseQuarto_complexity_formula 48 (by decide)).2.2.2.2.2.1 (by norm_num)

example : (rightSpecialFactors thueMorseQuarto 49).ncard = 3 := by
  exact (thueMorseQuarto_complexity_formula 49 (by decide)).2.2.2.2.2.2.1 (by norm_num)

example : (rightSpecialFactors thueMorseQuarto 56).ncard = 3 := by
  exact (thueMorseQuarto_complexity_formula 56 (by decide)).2.2.2.2.2.2.1 (by norm_num)

example : (rightSpecialFactors thueMorseQuarto 57).ncard = 2 := by
  exact (thueMorseQuarto_complexity_formula 57 (by decide)).2.2.2.2.2.2.2 (by norm_num)

example : (rightSpecialFactors thueMorseQuarto 63).ncard = 2 := by
  exact (thueMorseQuarto_complexity_formula 63 (by decide)).2.2.2.2.2.2.2 (by norm_num)

end MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityFormula
