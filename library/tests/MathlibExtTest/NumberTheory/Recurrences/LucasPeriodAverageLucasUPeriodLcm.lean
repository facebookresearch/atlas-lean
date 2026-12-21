/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodLcm

/-!
# Tests for periods of Lucas sequences modulo a least common multiple

Concrete instances of `MetaMathlibExt.lucasUPeriod_lcm` at Fibonacci parameters
and divisibility corollaries of its period equations.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodLcm

/-- Full periods at Fibonacci parameters distribute over `Nat.lcm 3 5`. -/
example : MetaMathlibExt.lucasUPeriod MetaMathlibExt.fibonacciLucasParams (Nat.lcm 3 5) =
    Nat.lcm (MetaMathlibExt.lucasUPeriod MetaMathlibExt.fibonacciLucasParams 3)
      (MetaMathlibExt.lucasUPeriod MetaMathlibExt.fibonacciLucasParams 5) :=
  (MetaMathlibExt.lucasUPeriod_lcm MetaMathlibExt.fibonacciLucasParams 3 5
    (by decide) (by decide) (by
      change IsCoprime ((3 * 5 : ℕ) : ℤ) (-1 : ℤ)
      exact ⟨0, -1, by decide⟩)).1

/-- Restricted periods at Fibonacci parameters distribute over `Nat.lcm 3 5`. -/
example : MetaMathlibExt.lucasURestrictedPeriod MetaMathlibExt.fibonacciLucasParams
      (Nat.lcm 3 5) =
    Nat.lcm (MetaMathlibExt.lucasURestrictedPeriod MetaMathlibExt.fibonacciLucasParams 3)
      (MetaMathlibExt.lucasURestrictedPeriod MetaMathlibExt.fibonacciLucasParams 5) :=
  (MetaMathlibExt.lucasUPeriod_lcm MetaMathlibExt.fibonacciLucasParams 3 5
    (by decide) (by decide) (by
      change IsCoprime ((3 * 5 : ℕ) : ℤ) (-1 : ℤ)
      exact ⟨0, -1, by decide⟩)).2.1

/-- Both second iterates at Fibonacci parameters distribute over `Nat.lcm 3 5`. -/
example : ((MetaMathlibExt.lucasUPeriod MetaMathlibExt.fibonacciLucasParams)^[2]
        (Nat.lcm 3 5) =
      Nat.lcm ((MetaMathlibExt.lucasUPeriod MetaMathlibExt.fibonacciLucasParams)^[2] 3)
        ((MetaMathlibExt.lucasUPeriod MetaMathlibExt.fibonacciLucasParams)^[2] 5)) ∧
    ((MetaMathlibExt.lucasURestrictedPeriod MetaMathlibExt.fibonacciLucasParams)^[2]
        (Nat.lcm 3 5) =
      Nat.lcm
        ((MetaMathlibExt.lucasURestrictedPeriod MetaMathlibExt.fibonacciLucasParams)^[2]
          3)
        ((MetaMathlibExt.lucasURestrictedPeriod MetaMathlibExt.fibonacciLucasParams)^[2]
          5)) :=
  (MetaMathlibExt.lucasUPeriod_lcm MetaMathlibExt.fibonacciLucasParams 3 5
    (by decide) (by decide) (by
      change IsCoprime ((3 * 5 : ℕ) : ℤ) (-1 : ℤ)
      exact ⟨0, -1, by decide⟩)).2.2 2 (by decide)

/-- The full period at `m` divides the full period at `Nat.lcm m n`. -/
theorem period_dvd_period_lcm (params : MetaMathlibExt.LucasSequenceParams) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hmn : IsCoprime ((m * n : ℕ) : ℤ) params.q) :
    MetaMathlibExt.lucasUPeriod params m ∣
      MetaMathlibExt.lucasUPeriod params (Nat.lcm m n) := by
  have h := (MetaMathlibExt.lucasUPeriod_lcm params m n hm hn hmn).1
  rw [h]
  exact Nat.dvd_lcm_left _ _

/-- The restricted period at `m` divides the restricted period at `Nat.lcm m n`. -/
theorem restrictedPeriod_dvd_restrictedPeriod_lcm
    (params : MetaMathlibExt.LucasSequenceParams) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hmn : IsCoprime ((m * n : ℕ) : ℤ) params.q) :
    MetaMathlibExt.lucasURestrictedPeriod params m ∣
      MetaMathlibExt.lucasURestrictedPeriod params (Nat.lcm m n) := by
  have h := (MetaMathlibExt.lucasUPeriod_lcm params m n hm hn hmn).2.1
  rw [h]
  exact Nat.dvd_lcm_left _ _

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodLcm
