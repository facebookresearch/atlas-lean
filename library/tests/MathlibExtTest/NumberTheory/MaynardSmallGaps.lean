/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSmallGaps
import MathlibExt.NumberTheory.MaynardSieve.Main
import MathlibExt.NumberTheory.MaynardSieve.ShiftDiscrepancy
import MathlibExt.NumberTheory.MaynardSmallGaps.AdmissibleTuples
import MathlibExt.NumberTheory.MaynardSmallGaps.LevelOfDistribution
import MathlibExt.NumberTheory.MaynardVariationalBounds
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Tests for Maynard's and GPY's small-gap theorems
-/

namespace MathlibExtTest.NumberTheory.MaynardSmallGaps

open Filter MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MathlibExt.NumberTheory.MaynardSmallGaps

-- Engelsma's admissible 105-tuple has diameter at most 600.
example : engelsmaTuple.card = 105 := card_engelsmaTuple

example : ∀ h ∈ engelsmaTuple, h ≤ 600 := le_600_of_mem_engelsmaTuple

example : 0 ∈ engelsmaTuple ∧ 600 ∈ engelsmaTuple ∧ 2 ∉ engelsmaTuple := by decide +kernel

-- Maynard's variational quantity for six shifts exceeds `2 / 0.971`.
example : (2 : ℝ) / 0.971 < maynardM 6 := by
  have := MathlibExt.NumberTheory.MaynardVariationalBounds.two_thousand_div_971_lt_maynardM_six
  norm_num at this ⊢
  linarith

example : (2 : ℝ) < maynardM 6 :=
  lt_of_lt_of_le (by norm_num)
    MathlibExt.NumberTheory.MaynardVariationalBounds.div_le_maynardM_six

-- A smooth Maynard profile in dimension `0`: the constant `1` on the one-point space.
example : IsSmoothMaynardProfile 0 fun _ => 1 := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · have : maynardSimplex 0 = Set.univ := by
      ext x; simp [maynardSimplex]
    simp [this]
  · simp [maynardI, MeasureTheory.measureReal_def, Real.volume_Icc_pi]

-- The Bombieri–Vinogradov theorem gives Maynard's sieve asymptotics at level `1/2`.
example : MaynardAsymptotics (1 / 2) :=
  maynardAsymptotics_of_level (1 / 2) (by norm_num) (by norm_num) fun θ h0 h1 =>
    elliottHalberstamAt_of_bombieriVinogradovBound
      MetaMathlibExt.NumberTheory.PrimeCounting.bombieriVinogradov θ h0 h1

-- The shifted discrepancy is `0` for `q = 1`, unlike Maynard's error term (5.16), which is at
-- least `1`.
example (N h a : ℕ) : shiftDisc N h 1 a = 0 := by
  simp [shiftDisc, Nat.mod_one]

-- For `q = 0`, `m % 0 = m` and `1 / φ(0) = 1 / 0 = 0` leave only the terms with `n + h = a`.
example (N h a : ℕ) : shiftDisc N h 0 a =
    ∑ n ∈ Finset.Ico N (2 * N) with n + h = a, ArithmeticFunction.vonMangoldt (n + h) := by
  simp [shiftDisc]

-- Bounded gaps between consecutive primes: `lim inf (p_{n+1} - p_n) < ∞`.
example : ∃ B : ℕ, ∃ᶠ n in atTop, Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ B :=
  WantedExt.NumberTheory.MaynardSmallGaps.frequently_nth_prime_add_sub_le_of_exists 1

end MathlibExtTest.NumberTheory.MaynardSmallGaps
