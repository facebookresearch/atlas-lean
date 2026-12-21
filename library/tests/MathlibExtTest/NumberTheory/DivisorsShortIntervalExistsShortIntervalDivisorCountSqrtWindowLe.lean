/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountSqrtWindowLe
import Mathlib.Tactic.NormNum

/-! # Tests for divisors near `√(a n / b)`

At `a = b = 1` the window is `[√n, √n + √(i √n)]`. For `n = 144` and `i = 3` it is `[12, 18]`,
which holds the three divisors `12`, `16` and `18` of `144`. The explicit bound also applies when
`a` and `b` are not coprime, as for `a = b = 2`.
-/

namespace MathlibExtTest.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountSqrtWindowLe

open MetaMathlibExt

-- At `a = b = 1` the statement bounds the divisors in `[√n, √n + √(i √n)]`.
example : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, 1 ≤ i →
    (shortIntervalDivisorCount n (Real.sqrt ((1 : ℕ) * n / (1 : ℕ)))
        (Real.sqrt (i * Real.sqrt ((1 : ℕ) * n / (1 : ℕ)) / (1 : ℕ))) : ℝ) ≤
      C * min (i : ℝ) (i / (4 * 1 * 1 * n).primeFactors.card +
        (4 * 1 * 1 * n).primeFactors.card * Real.log (4 * 1 * 1 * n).primeFactors.card ^ 2) :=
  exists_shortIntervalDivisorCount_sqrt_window_le 1 1 (by norm_num) (by norm_num)
    (Nat.coprime_one_left 1)

-- The explicit bound holds for `a = b = 2`, which are not coprime.
example (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) :
    (shortIntervalDivisorCount n (Real.sqrt ((2 : ℕ) * n / (2 : ℕ)))
        (Real.sqrt (i * Real.sqrt ((2 : ℕ) * n / (2 : ℕ)) / (2 : ℕ))) : ℝ) ≤
      2048 * min (i : ℝ) (i / (4 * 2 * 2 * n).primeFactors.card +
        (4 * 2 * 2 * n).primeFactors.card * Real.log (4 * 2 * 2 * n).primeFactors.card ^ 2) :=
  shortIntervalDivisorCount_sqrt_window_le 2 2 (by norm_num) (by norm_num) n hn i hi

-- At `a = b = 1`, `n = 144` and `i = 3` the window `[12, 18]` holds the divisors `12`, `16` and
-- `18`.
example : shortIntervalDivisorCount 144 (Real.sqrt ((1 : ℕ) * (144 : ℕ) / (1 : ℕ)))
    (Real.sqrt ((3 : ℕ) * Real.sqrt ((1 : ℕ) * (144 : ℕ) / (1 : ℕ)) / (1 : ℕ))) = 3 := by
  have h12 : Real.sqrt ((1 : ℕ) * (144 : ℕ) / (1 : ℕ)) = 12 := by
    rw [show ((1 : ℕ) * (144 : ℕ) / (1 : ℕ) : ℝ) = 12 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h6 : Real.sqrt ((3 : ℕ) * 12 / (1 : ℕ)) = 6 := by
    rw [show ((3 : ℕ) * 12 / (1 : ℕ) : ℝ) = 6 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h12, h6]
  unfold shortIntervalDivisorCount
  have hfilter : (Nat.divisors 144).filter (fun d : ℕ => (12 : ℝ) ≤ d ∧ (d : ℝ) ≤ 12 + 6) =
      (Nat.divisors 144).filter (fun d : ℕ => 12 ≤ d ∧ d ≤ 18) := by
    refine Finset.filter_congr fun d _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : (d : ℝ) ≤ 18 := by linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2'⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by exact_mod_cast h1, ?_⟩
      have : (d : ℝ) ≤ 18 := by exact_mod_cast h2
      linarith
  rw [hfilter]
  decide

end MathlibExtTest.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountSqrtWindowLe
