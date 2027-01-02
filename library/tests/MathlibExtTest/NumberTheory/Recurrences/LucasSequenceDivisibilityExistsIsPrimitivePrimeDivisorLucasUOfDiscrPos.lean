/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityExistsIsPrimitivePrimeDivisorLucasUOfDiscrPos
import MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne
import Mathlib.Tactic.IntervalCases

/-! # Tests for primitive prime divisors of real Lucas sequences -/

open MetaMathlibExt MathlibExtTest.NumberTheory.Recurrences

-- These roots are -1 and -2, so even-indexed terms are negative.
private abbrev negativeParams : LucasSequenceParams := ⟨-3, 2, by decide⟩

open LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne in
example : ∃ p, IntegerSequence.IsPrimitivePrimeDivisor (lucasU negativeParams) 8 p :=
  exists_isPrimitivePrimeDivisor_lucasU_of_discr_pos negativeParams
    (nondegenerate_of_positive_discriminant _ (by decide) (by decide))
    (by decide) (by decide) 8 (by decide) (by decide)

example : lucasU negativeParams 8 = -255 ∧
    IntegerSequence.IsPrimitivePrimeDivisor (lucasU negativeParams) 8 17 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun s hs hsn => ?_⟩
  interval_cases s <;> decide

-- A prime dividing the discriminant is allowed when it first divides the sequence at this index.
example : IntegerSequence.IsPrimitivePrimeDivisor (lucasU fibonacciLucasParams) 5 5 := by
  refine ⟨by decide, by decide, by decide, by decide, fun s hs hsn => ?_⟩
  interval_cases s <;> decide

-- The exclusion at six is necessary: the sole prime factor of F₆ = 8 already divides F₃.
example : ¬ ∃ p, IntegerSequence.IsPrimitivePrimeDivisor (lucasU fibonacciLucasParams) 6 p := by
  rintro ⟨p, hp⟩
  have hd : p ∣ 2 ^ 3 := Int.natCast_dvd.mp hp.dvd
  have he := (Nat.prime_dvd_prime_iff_eq hp.prime Nat.prime_two).mp (hp.prime.dvd_of_dvd_pow hd)
  subst p
  exact hp.not_dvd_of_lt (s := 3) (by decide) (by decide) (by decide)
