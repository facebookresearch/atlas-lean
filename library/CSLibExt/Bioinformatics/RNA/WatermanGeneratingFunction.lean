/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The generating function of Waterman's numbers

* `Cslib.Bioinformatics.RNA.PartitionFunction.watermanNumber_generatingFunction`: the generating
  function $y = \sum_{n \ge m} S_m(n)\, x^n$ of Waterman's numbers from the index $m$ on satisfies
  $x^2 y^2 - (1 - \sum_{k=1}^{m+1} x^k)\, y + x^m = 0$ as a formal power series with integer
  coefficients.
-/

public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.PartitionFunction

open PowerSeries Finset

-- Waterman's numbers are `1` up to the index `m + 1`: the sum in the recursion is empty there.
private theorem watermanNumber_eq_one {m n : ℕ} (hn : n ≤ m + 1) : watermanNumber m n = 1 := by
  induction n with
  | zero => simp [watermanNumber]
  | succ n ih =>
    rw [watermanNumber, ih (by omega), Finset.sum_eq_zero fun k _ => ite_eq_right (by omega),
      add_zero]

-- With the generating function `Y` of all of Waterman's numbers, the recursion reads
-- `Y = 1 + X Y + X² y Y`. As `S_m(n) = 1` for `n < m`, `Y = y + ∑_{k < m} X ^ k`, and the identity
-- follows with the geometric sum `(∑_{k < m} X ^ k) (X - 1) = X ^ m - 1`.
/-- **Functional equation for the generating function of Waterman's numbers.** Fix a natural
number $m$ (the minimum hairpin size; $m = 0$ is allowed) and let $S_m(n)$ be Waterman's numbers,
defined by $S_m(0) = 1$ and

$$S_m(n + 1) = S_m(n) + \sum_{k=m}^{n-1} S_m(k)\, S_m(n - 1 - k) \qquad (n \ge 0),$$

where an empty sum is $0$. Let $y = \sum_{n \ge m} S_m(n)\, x^n$ be the generating function of
these numbers from the index $m$ on (for $m = 0$, of all of them), a formal power series in $x$
with integer coefficients. Then, as formal power series,

$$x^2 y^2 - \Big(1 - \sum_{k=1}^{m+1} x^k\Big)\, y + x^m = 0.$$

Source: as stated on the repository page `graph/roadmap/Biology/bioinformatics/`
`rna-secondary-structure/nussinov-algorithm-for-rna-secondary-structure/`
`rna-secondary-structure/generating-function-of-waterman-numbers.md`, which credits P. R. Stein
and M. S. Waterman, *On some new sequences generalizing the Catalan and Motzkin numbers*,
Discrete Math. 26 (1979) (Section 3, equations (7)–(9), pp. 263–264) (not read; unverified). -/
theorem watermanNumber_generatingFunction (m : ℕ) {y : ℤ⟦X⟧}
    (hy : y = PowerSeries.mk fun n => if m ≤ n then (watermanNumber m n : ℤ) else 0) :
    X ^ 2 * y ^ 2 - (1 - ∑ k ∈ Icc 1 (m + 1), X ^ k) * y + X ^ m = 0 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ⟦X⟧, Y = PowerSeries.mk fun n => (watermanNumber m n : ℤ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℤ⟦X⟧, P = ∑ k ∈ range m, X ^ k := ⟨_, rfl⟩
  have hcy : ∀ n, coeff n y = if m ≤ n then (watermanNumber m n : ℤ) else 0 := fun n => by
    rw [hy, coeff_mk]
  have hcY : ∀ n, coeff n Y = (watermanNumber m n : ℤ) := fun n => by rw [hY, coeff_mk]
  -- Waterman's recursion as an identity of power series.
  have h1 : Y = 1 + X * Y + X ^ 2 * (y * Y) := by
    ext n
    rcases n with _ | _ | n
    · simp [hcY, watermanNumber]
    · simp [hcY, coeff_X_pow_mul', coeff_succ_X_mul, watermanNumber]
    · rw [map_add, map_add, coeff_one, ite_eq_right (show n + 1 + 1 ≠ 0 by omega), zero_add,
        coeff_succ_X_mul, coeff_X_pow_mul', ite_eq_left (show 2 ≤ n + 1 + 1 by omega),
        show n + 1 + 1 - 2 = n by omega, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range, hcY, hcY,
        watermanNumber]
      push_cast
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [hcy, hcY]
      split_ifs <;> simp
  -- The generating function of all of Waterman's numbers is `y` plus `∑_{k < m} X ^ k`.
  have h2 : Y = y + P := by
    ext n
    rw [map_add, hcY, hcy, hP, map_sum]
    simp only [coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h h' h'
    · omega
    · simp
    · simp [watermanNumber_eq_one (show n ≤ m + 1 by omega)]
    · omega
  -- The powers `X, …, X ^ (m + 1)`: the first one, then `X²` times the powers below `m`.
  have h3 : ∑ k ∈ Icc 1 (m + 1), (X : ℤ⟦X⟧) ^ k = X + X ^ 2 * P := by
    rw [hP, Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show m + 1 + 1 - 1 = m + 1 by omega, Finset.sum_range_succ', add_comm]
    simp only [add_zero, pow_one]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  have h4 : P * (X - 1) = X ^ m - 1 := by
    rw [hP, geom_sum_mul]
  rw [h2] at h1
  linear_combination y * h3 - h4 - h1

end Cslib.Bioinformatics.RNA.PartitionFunction
