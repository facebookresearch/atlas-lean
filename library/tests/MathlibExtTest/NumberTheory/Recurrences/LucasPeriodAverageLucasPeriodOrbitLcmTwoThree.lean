/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodOrbitLcmTwoThree
import Mathlib.RingTheory.Int.Basic

/-!
# Tests for orbit lcms at two and three

Concrete Lucas parameters exercise every existence criterion and congruence branch of
`MetaMathlibExt.lucasPeriodOrbitLcm_two_three`. Exact periods give the closing orbit
`72 → 24 → 24` for the Fibonacci sequence and test the prime-factor conclusion.

## Main results

The examples verify the distinguished cases of
`MetaMathlibExt.lucasPeriodOrbitLcm_two_three` on positive moduli and nondegenerate parameters.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.9.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodOrbitLcmTwoThree

open MetaMathlibExt

private def testParams (p q : ℤ) (hq : q ≠ 0) : LucasSequenceParams := ⟨p, q, hq⟩

example : ∃ k, LucasPeriodOrbitCloses (testParams (1) (-1) (by decide)) 2 k := by
  exact ((lucasPeriodOrbitLcm_two_three (testParams (1) (-1) (by decide))).1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)).mpr
    (by with_unfolding_all decide +kernel)

example : ¬ ∃ k, LucasPeriodOrbitCloses (testParams (5) (3) (by decide)) 2 k := by
  intro hc
  have h := ((lucasPeriodOrbitLcm_two_three (testParams (5) (3) (by decide))).1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)).mp hc
  revert h
  with_unfolding_all decide +kernel

example : ∃ k, LucasPeriodOrbitCloses (testParams (4) (3) (by decide)) 2 k := by
  exact ((lucasPeriodOrbitLcm_two_three (testParams (4) (3) (by decide))).2.1
    (by with_unfolding_all decide +kernel)).mpr (by with_unfolding_all decide +kernel)

example : ¬ ∃ k, LucasPeriodOrbitCloses (testParams (4) (2) (by decide)) 2 k := by
  intro hc
  have h := ((lucasPeriodOrbitLcm_two_three (testParams (4) (2) (by decide))).2.1
    (by with_unfolding_all decide +kernel)).mp hc
  revert h
  with_unfolding_all decide +kernel

example : lucasPeriodOrbitLcm (testParams (5) (1) (by decide)) 3 = 3 ∨ 6 ∣ lucasPeriodOrbitLcm (testParams (5) (1) (by decide)) 3 := by
  have h := (lucasPeriodOrbitLcm_two_three (testParams (5) (1) (by decide))).2.2.2.2.2.2.2.2.1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)
  exact (lucasPeriodOrbitLcm_two_three (testParams (5) (1) (by decide))).2.2.1 h.2.1

example : lucasPeriodOrbitLcm (testParams (3) (1) (by decide)) 3 = 3 ∨ 6 ∣ lucasPeriodOrbitLcm (testParams (3) (1) (by decide)) 3 := by
  have h := (lucasPeriodOrbitLcm_two_three (testParams (3) (1) (by decide))).2.2.2.2.2.2.2.2.2.2.2.1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)
  exact (lucasPeriodOrbitLcm_two_three (testParams (3) (1) (by decide))).2.2.1 h.2.1

example : (∃ k, LucasPeriodOrbitCloses (testParams (5) (4) (by decide)) 3 k) ∧ lucasPeriodOrbitLcm (testParams (5) (4) (by decide)) 3 = 3 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (5) (4) (by decide))).2.2.2.1.mpr
    (by with_unfolding_all decide +kernel)

example : (5 : ℤ) ≡ -1 [ZMOD 3] ∧ (-4 : ℤ) ≡ -1 [ZMOD 3] := by
  have h := (lucasPeriodOrbitLcm_two_three (testParams (5) (4) (by decide))).2.2.2.1
  exact h.mp (h.mpr (by with_unfolding_all decide +kernel))

example : ¬ ((∃ k, LucasPeriodOrbitCloses (testParams (3) (1) (by decide)) 3 k) ∧ lucasPeriodOrbitLcm (testParams (3) (1) (by decide)) 3 = 3) := by
  intro hc
  have h := (lucasPeriodOrbitLcm_two_three (testParams (3) (1) (by decide))).2.2.2.1.mp hc
  revert h
  with_unfolding_all decide +kernel

example : (∃ k, LucasPeriodOrbitCloses (testParams (3) (1) (by decide)) 3 k) ∧ 6 ∣ lucasPeriodOrbitLcm (testParams (3) (1) (by decide)) 3 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (3) (1) (by decide))).2.2.2.2.1.mpr
    (by with_unfolding_all decide +kernel)

example : ¬ ((∃ k, LucasPeriodOrbitCloses (testParams (5) (1) (by decide)) 3 k) ∧ 6 ∣ lucasPeriodOrbitLcm (testParams (5) (1) (by decide)) 3) := by
  intro hc
  have h := (lucasPeriodOrbitLcm_two_three (testParams (5) (1) (by decide))).2.2.2.2.1.mp hc
  revert h
  with_unfolding_all decide +kernel

example : ¬ ((∃ k, LucasPeriodOrbitCloses (testParams (4) (2) (by decide)) 3 k) ∧ 6 ∣ lucasPeriodOrbitLcm (testParams (4) (2) (by decide)) 3) := by
  intro hc
  have h := (lucasPeriodOrbitLcm_two_three (testParams (4) (2) (by decide))).2.2.2.2.1.mp hc
  revert h
  with_unfolding_all decide +kernel

example : ¬ ∃ k, LucasPeriodOrbitCloses (testParams (7) (3) (by decide)) 3 k := by
  intro hc
  rcases (lucasPeriodOrbitLcm_two_three (testParams (7) (3) (by decide))).2.2.1 hc with heq | hd
  · have h := (lucasPeriodOrbitLcm_two_three (testParams (7) (3) (by decide))).2.2.2.1.mp ⟨hc, heq⟩
    revert h
    with_unfolding_all decide +kernel
  · have h := (lucasPeriodOrbitLcm_two_three (testParams (7) (3) (by decide))).2.2.2.2.1.mp ⟨hc, hd⟩
    revert h
    with_unfolding_all decide +kernel

example : ¬ ∃ k, LucasPeriodOrbitCloses (testParams (4) (2) (by decide)) 3 k := by
  intro hc
  rcases (lucasPeriodOrbitLcm_two_three (testParams (4) (2) (by decide))).2.2.1 hc with heq | hd
  · have h := (lucasPeriodOrbitLcm_two_three (testParams (4) (2) (by decide))).2.2.2.1.mp ⟨hc, heq⟩
    revert h
    with_unfolding_all decide +kernel
  · have h := (lucasPeriodOrbitLcm_two_three (testParams (4) (2) (by decide))).2.2.2.2.1.mp ⟨hc, hd⟩
    revert h
    with_unfolding_all decide +kernel

example : (∃ k, LucasPeriodOrbitCloses (testParams (4) (3) (by decide)) 2 k) ∧ lucasPeriodOrbitLcm (testParams (4) (3) (by decide)) 2 = 2 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (4) (3) (by decide))).2.2.2.2.2.1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)

example : (∃ k, LucasPeriodOrbitCloses (testParams (1) (-1) (by decide)) 2 k) ∧
    (∃ k, LucasPeriodOrbitCloses (testParams (1) (-1) (by decide)) 3 k) ∧
    lucasPeriodOrbitLcm (testParams (1) (-1) (by decide)) 2 = 24 ∧ lucasPeriodOrbitLcm (testParams (1) (-1) (by decide)) 3 = 24 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (1) (-1) (by decide))).2.2.2.2.2.2.1
    (Or.inl (by with_unfolding_all decide +kernel)) (by with_unfolding_all decide +kernel)

example : (∃ k, LucasPeriodOrbitCloses (testParams (5) (-1) (by decide)) 2 k) ∧
    (∃ k, LucasPeriodOrbitCloses (testParams (5) (-1) (by decide)) 3 k) ∧
    lucasPeriodOrbitLcm (testParams (5) (-1) (by decide)) 2 = 24 ∧ lucasPeriodOrbitLcm (testParams (5) (-1) (by decide)) 3 = 24 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (5) (-1) (by decide))).2.2.2.2.2.2.1
    (Or.inr (by with_unfolding_all decide +kernel)) (by with_unfolding_all decide +kernel)

example : (∃ k, LucasPeriodOrbitCloses (testParams (7) (1) (by decide)) 2 k) ∧
    (∃ k, LucasPeriodOrbitCloses (testParams (7) (1) (by decide)) 3 k) ∧
    lucasPeriodOrbitLcm (testParams (7) (1) (by decide)) 2 = 6 ∧ lucasPeriodOrbitLcm (testParams (7) (1) (by decide)) 3 = 6 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (7) (1) (by decide))).2.2.2.2.2.2.2.1
    (Or.inl (by with_unfolding_all decide +kernel))

example : (∃ k, LucasPeriodOrbitCloses (testParams (3) (-1) (by decide)) 2 k) ∧
    (∃ k, LucasPeriodOrbitCloses (testParams (3) (-1) (by decide)) 3 k) ∧
    lucasPeriodOrbitLcm (testParams (3) (-1) (by decide)) 2 = 6 ∧ lucasPeriodOrbitLcm (testParams (3) (-1) (by decide)) 3 = 6 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (3) (-1) (by decide))).2.2.2.2.2.2.2.1
    (Or.inr (by with_unfolding_all decide +kernel))

example : (∃ k, LucasPeriodOrbitCloses (testParams (5) (1) (by decide)) 2 k) ∧
    (∃ k, LucasPeriodOrbitCloses (testParams (5) (1) (by decide)) 3 k) ∧
    lucasPeriodOrbitLcm (testParams (5) (1) (by decide)) 2 = 6 ∧ lucasPeriodOrbitLcm (testParams (5) (1) (by decide)) 3 = 3 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (5) (1) (by decide))).2.2.2.2.2.2.2.2.1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)

example : (∃ k, LucasPeriodOrbitCloses (testParams (6) (-1) (by decide)) 3 k) ∧ lucasPeriodOrbitLcm (testParams (6) (-1) (by decide)) 3 = 6 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (6) (-1) (by decide))).2.2.2.2.2.2.2.2.2.1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)

example : (∃ k, LucasPeriodOrbitCloses (testParams (6) (1) (by decide)) 3 k) ∧ lucasPeriodOrbitLcm (testParams (6) (1) (by decide)) 3 = 12 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (6) (1) (by decide))).2.2.2.2.2.2.2.2.2.2.1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)

example : (∃ k, LucasPeriodOrbitCloses (testParams (3) (1) (by decide)) 2 k) ∧
    (∃ k, LucasPeriodOrbitCloses (testParams (3) (1) (by decide)) 3 k) ∧
    lucasPeriodOrbitLcm (testParams (3) (1) (by decide)) 2 = 12 ∧ lucasPeriodOrbitLcm (testParams (3) (1) (by decide)) 3 = 12 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (3) (1) (by decide))).2.2.2.2.2.2.2.2.2.2.2.1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)

example : (∃ k, LucasPeriodOrbitCloses (testParams (2) (-1) (by decide)) 3 k) ∧ lucasPeriodOrbitLcm (testParams (2) (-1) (by decide)) 3 = 24 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (2) (-1) (by decide))).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Or.inl (by with_unfolding_all decide +kernel)) (by with_unfolding_all decide +kernel)

example : (∃ k, LucasPeriodOrbitCloses (testParams (4) (-1) (by decide)) 3 k) ∧ lucasPeriodOrbitLcm (testParams (4) (-1) (by decide)) 3 = 24 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (4) (-1) (by decide))).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Or.inr (by with_unfolding_all decide +kernel)) (by with_unfolding_all decide +kernel)

example : (∃ k, LucasPeriodOrbitCloses (testParams (4) (1) (by decide)) 3 k) ∧ lucasPeriodOrbitLcm (testParams (4) (1) (by decide)) 3 = 6 := by
  exact (lucasPeriodOrbitLcm_two_three (testParams (4) (1) (by decide))).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by with_unfolding_all decide +kernel) (by with_unfolding_all decide +kernel)

private theorem fibonacci_period (m : ℕ) (hm : 0 < m)
    (hreturn : (fun s : ZMod m × ZMod m => (s.2, s.2 + s.1))^[24] (0, 1) = (0, 1))
    (hmin : ∀ r : Fin 24, 0 < r.val →
      (fun s : ZMod m × ZMod m => (s.2, s.2 + s.1))^[r.val] (0, 1) ≠ (0, 1)) :
    lucasUPeriod (testParams 1 (-1) (by decide)) m = 24 := by
  have hcop : IsCoprime (m : ℤ) (testParams 1 (-1) (by decide)).q := by
    change IsCoprime (m : ℤ) (-1)
    exact isCoprime_one_right.neg_right
  have hpos := (lucasUPeriod_isPeriod_of_secondOrder (testParams 1 (-1) (by decide)) m
    hm hcop _ (lucasU_add_two _)).1
  have hreturn' : Function.IsPeriodicPt
      (fun s : ZMod m × ZMod m => (s.2, s.2 + s.1)) 24 (0, 1) := hreturn
  have heq : lucasUPeriod (testParams 1 (-1) (by decide)) m = Function.minimalPeriod
      (fun s : ZMod m × ZMod m => (s.2, s.2 + s.1)) (0, 1) := by
    simp only [lucasUPeriod, testParams, Int.cast_one, Int.cast_neg, one_mul,
      neg_one_mul, sub_neg_eq_add]
  have hle : lucasUPeriod (testParams 1 (-1) (by decide)) m ≤ 24 := by
    rw [heq]
    exact hreturn'.minimalPeriod_le (by decide)
  apply le_antisymm hle
  by_contra hlt
  have hlt' : lucasUPeriod (testParams 1 (-1) (by decide)) m < 24 := by omega
  apply hmin ⟨_, hlt'⟩ hpos
  change (fun s : ZMod m × ZMod m => (s.2, s.2 + s.1))^[lucasUPeriod
    (testParams 1 (-1) (by decide)) m] (0, 1) = (0, 1)
  rw [heq]
  exact Function.iterate_minimalPeriod

private theorem fibonacci_period_twenty_four :
    lucasUPeriod (testParams 1 (-1) (by decide)) 24 = 24 := by
  apply fibonacci_period 24 (by decide)
  · decide +kernel
  · decide +kernel

private theorem fibonacci_period_seventy_two :
    lucasUPeriod (testParams 1 (-1) (by decide)) 72 = 24 := by
  apply fibonacci_period 72 (by decide)
  · decide +kernel
  · decide +kernel

example : ∀ l : ℕ, l.Prime →
    l ∣ lucasPeriodOrbitLcm (testParams 1 (-1) (by decide)) 72 → l ∣ 6 := by
  have hc : LucasPeriodOrbitCloses (testParams 1 (-1) (by decide)) 72 1 := by
    refine ⟨⟨1, by decide, ?_⟩, ?_⟩
    · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        fibonacci_period_seventy_two, fibonacci_period_twenty_four]
    · intro i _
      change IsCoprime _ (-1)
      exact isCoprime_one_right.neg_right
  apply (lucasPeriodOrbitLcm_two_three (testParams 1 (-1) (by decide))).2.2.2.2.2.2.2.2.2.2.2.2.2.2 72
    (by decide) ?_ ⟨1, hc⟩
  intro l hl hd
  change l ∣ 2 ^ 3 * 3 ^ 2 at hd
  rcases hl.dvd_mul.mp hd with h | h
  · exact (hl.dvd_of_dvd_pow h).trans (by decide : 2 ∣ 6)
  · exact (hl.dvd_of_dvd_pow h).trans (by decide : 3 ∣ 6)

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodOrbitLcmTwoThree
