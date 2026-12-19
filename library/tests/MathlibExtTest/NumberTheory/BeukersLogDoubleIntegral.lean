/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BeukersLogDoubleIntegral

/-!
# Tests for Beukers's logarithmic double integral

Specializations of
`MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted.beukersLogDoubleIntegral_eq_and_denominator`
cover equal positive exponents and both orders of unequal positive exponents.
-/

namespace MathlibExtTest.NumberTheory.BeukersLogDoubleIntegral

open MathlibExt.NumberTheory.BeukersLogDoubleIntegralWanted

example :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, beukersLogIntegrand 1 1 x y) =
      2 * ((riemannZeta (3 : ℂ)).re - 1) := by
  simpa using (beukersLogDoubleIntegral_eq_and_denominator 1 1).2.1

example :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, beukersLogIntegrand 1 3 x y) =
      13 / 72 := by
  have h := (beukersLogDoubleIntegral_eq_and_denominator 1 3).2.1
  norm_num [Finset.sum_Icc_succ_top] at h ⊢
  exact h

example :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, beukersLogIntegrand 3 1 x y) =
      13 / 72 := by
  have h := (beukersLogDoubleIntegral_eq_and_denominator 3 1).2.1
  norm_num [Finset.sum_Icc_succ_top] at h ⊢
  exact h

example :
    0 < (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, beukersLogIntegrand 1 3 x y) := by
  obtain ⟨q, hq, heq, _⟩ :=
    (beukersLogDoubleIntegral_eq_and_denominator 1 3).2.2 (by decide)
  rw [← heq]
  exact_mod_cast hq

example :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) = 13 / 72 ∧ q.den ∣ (Nat.lcmUpto 3) ^ 3 := by
  obtain ⟨q, hq, heq, hden⟩ :=
    (beukersLogDoubleIntegral_eq_and_denominator 1 3).2.2 (by decide)
  have h := (beukersLogDoubleIntegral_eq_and_denominator 1 3).2.1
  norm_num [Finset.sum_Icc_succ_top] at h
  exact ⟨q, hq, heq.trans h, hden⟩

end MathlibExtTest.NumberTheory.BeukersLogDoubleIntegral
