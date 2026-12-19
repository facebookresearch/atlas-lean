/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.PeriodicExpansion

set_option autoImplicit false

open PadicInt MetaMathlibExt

namespace PadicIntPeriodicExpansionTest

variable {p : ℕ} [Fact p.Prime]

/-- Shifting: the digits of `A + p ^ m * c` past place `m` are those of `c`. -/
theorem test_padicDigit_shift (c : ℤ_[p]) (n : ℕ) :
    padicDigit (((1 : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ 1 * c) (1 + n) = padicDigit c n :=
  padicDigit_natCast_add_pow_mul (by simpa using (Fact.out : p.Prime).one_lt) c n

/-- `-1` has a purely periodic `p`-adic expansion (all digits `p - 1`). -/
theorem test_neg_one_periodic :
    ∃ k, 0 < k ∧ Function.Periodic (padicExpansion (-1 : ℤ_[p])) k := by
  refine (periodic_padicExpansion_iff (r := -1) ?_ ?_).mpr ⟨le_rfl, by norm_num⟩
  · simp
  · simp

/-- `1` has no purely periodic `p`-adic expansion: it does not lie in `[-1, 0)`. -/
theorem test_one_not_periodic :
    ¬ ∃ k, 0 < k ∧ Function.Periodic (padicExpansion (1 : ℤ_[p])) k := by
  rw [periodic_padicExpansion_iff (r := 1) (by simp) (by simp)]
  norm_num

/-- Natural numbers have eventually periodic `p`-adic expansions. -/
theorem test_natCast_eventuallyPeriodic (n : ℕ) :
    IsEventuallyPeriodic (padicExpansion (n : ℤ_[p])) :=
  (isEventuallyPeriodic_padicExpansion_iff _).mpr ⟨n, by simp⟩

/-- A `p`-adic integer with an eventually periodic expansion is rational. -/
theorem test_rat_of_eventuallyPeriodic {a : ℤ_[p]}
    (h : IsEventuallyPeriodic (padicExpansion a)) : ∃ r : ℚ, (a : ℚ_[p]) = r :=
  (isEventuallyPeriodic_padicExpansion_iff a).mp h

/-- In `ℚ_[p]`: every `p`-adic integer `p ^ k * r` with `r` rational has an eventually periodic
expansion. -/
theorem test_padic_rat (r : ℚ) (k : ℤ) (a : ℤ_[p]) (ha : (a : ℚ_[p]) = (p : ℚ_[p]) ^ k * r) :
    IsEventuallyPeriodic (padicExpansion a) :=
  (Padic.exists_ratCast_eq_iff_forall_isEventuallyPeriodic (r : ℚ_[p])).mp ⟨r, rfl⟩ k a ha

end PadicIntPeriodicExpansionTest
