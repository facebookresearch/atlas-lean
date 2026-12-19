/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPMotzkinZeroDensity

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the density of Motzkin zeros

The modulus three exercises a vanishing central trinomial digit and the density-one branch.
The modulus five exercises nonvanishing digits and evaluates the density formula to one tenth.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Corollary 4. The paper's conjecture-conditional middle clause is
omitted.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.GeneralizedMotzkinModPMotzkinZeroDensity

open MetaMathlibExt

example : ({n | generalizedMotzkin 1 1 n ≡ 0 [ZMOD 3]} : Set ℕ).HasDensity 1 := by
  apply (motzkin_zero_density 3 (by decide)).1
  refine ⟨2, by decide, ?_⟩
  have h : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  rw [h]
  decide

example : ({n | generalizedMotzkin 1 1 n ≡ 0 [ZMOD 5]} : Set ℕ).HasDensity (1 / 10) ∧
    2 / ((5 : ℝ) * 4) ≤ (1 / 10 : ℝ) := by
  have hv := centralTrinomial_one_one_values
  have h0 : centralTrinomial 1 1 0 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[0]!) hv
  have h1 : centralTrinomial 1 1 1 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[1]!) hv
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) hv
  have h3 : centralTrinomial 1 1 3 = 7 := by
    simpa using congrArg (fun l : List ℤ => l[3]!) hv
  have h4 : centralTrinomial 1 1 4 = 19 := by
    simpa using congrArg (fun l : List ℤ => l[4]!) hv
  have hT : ∀ r < 5, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD 5]) := by
    intro r hr
    interval_cases r <;> simp only [h0, h1, h2, h3, h4] <;> decide
  have hm := generalizedMotzkin_one_one_values
  have hm0 : generalizedMotzkin 1 1 0 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[0]!) hm
  have hm1 : generalizedMotzkin 1 1 1 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[1]!) hm
  have hm2 : generalizedMotzkin 1 1 2 = 2 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) hm
  have h := (motzkin_zero_density 5 (by decide)).2 hT (by decide)
  norm_num [Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton,
    h0, h1, h2, h3, h4, hm0, hm1, hm2, Int.ModEq] at h
  exact ⟨h, by norm_num⟩

end MathlibExtTest.Combinatorics.Enumerative.GeneralizedMotzkinModPMotzkinZeroDensity
