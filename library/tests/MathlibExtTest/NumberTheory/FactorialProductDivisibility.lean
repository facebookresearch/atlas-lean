/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FactorialProductDivisibility
import Mathlib.Tactic.Linarith

namespace MathlibExt.NumberTheory.FactorialProductDivisibilityErdosProblem401Wanted

example : factorialProductDivisibility := factorialProductDivisibility_holds

/-- For every constant `C` some number `r` of primes is enough. -/
example (C : ℝ) : ∃ r, 1 ≤ r ∧ {n : ℕ | ∃ a₁ a₂ : ℕ, 0 < a₁ ∧ 0 < a₂ ∧
    (n : ℝ) + C * Real.log n < a₁ + a₂ ∧ a₁.factorial * a₂.factorial ∣
      n.factorial * (∏ i ∈ Finset.range r, Nat.nth Nat.Prime i) ^ n}.Infinite := by
  obtain ⟨f, hf, h⟩ := factorialProductDivisibility_holds
  obtain ⟨r, hC, hr⟩ := ((hf.eventually_ge_atTop C).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨r, hr, (h r hr).mono ?_⟩
  rintro n ⟨a, b, ha, hb, hab, hd⟩
  refine ⟨a, b, ha, hb, ?_, hd⟩
  linarith [mul_le_mul_of_nonneg_right hC (Real.log_natCast_nonneg n)]

end MathlibExt.NumberTheory.FactorialProductDivisibilityErdosProblem401Wanted
