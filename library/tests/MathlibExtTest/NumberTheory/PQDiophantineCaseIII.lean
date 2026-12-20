/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SDiophantineTuples

namespace MetaMathlibExt

-- Both allowed primes occur in the product of this pair plus one.
example : IsSDiophantineTuple {7, 5} {1, 34} ∧
    1 * 34 + 1 = 7 ^ padicValNat 7 (1 * 34 + 1) * 5 ^ padicValNat 5 (1 * 34 + 1) := by
  have h7 : (7 : ℕ).primeFactors = {7} := by
    simpa only [pow_one] using Nat.primeFactors_prime_pow (by decide : 1 ≠ 0) Nat.prime_seven
  have h5 : (5 : ℕ).primeFactors = {5} := by
    simpa only [pow_one] using Nat.primeFactors_prime_pow (by decide : 1 ≠ 0) Nat.prime_five
  have h35 : (35 : ℕ).primeFactors ⊆ {7, 5} := by
    change (7 * 5 : ℕ).primeFactors ⊆ {7, 5}
    rw [Nat.primeFactors_mul (by decide) (by decide), h7, h5]
    simp
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (hxy rfl).elim | exact h35
  · let : Fact (7 : ℕ).Prime := ⟨Nat.prime_seven⟩
    let : Fact (5 : ℕ).Prime := ⟨Nat.prime_five⟩
    change 7 ^ 1 * 5 ^ 1 =
      7 ^ padicValNat 7 (7 ^ 1 * 5 ^ 1) * 5 ^ padicValNat 5 (7 ^ 1 * 5 ^ 1)
    rw [Nat.padicValNat_def, Nat.padicValNat_def, multiplicity_mul_pow_left 1 1 (by decide),
      multiplicity_mul_pow_right 1 1 (by decide)]

-- The published API retains the hypotheses and both conclusions at the smallest allowed primes.
example {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hS : IsSDiophantineTuple {7, 5} {a, b, c, d})
    (hcase : padicValNat 7 (a * c + 1) = 0 ∧ padicValNat 7 (b * d + 1) = 0 ∧
      0 < padicValNat 7 (a * b + 1) ∧ padicValNat 7 (a * b + 1) = padicValNat 7 (a * d + 1) ∧
      padicValNat 7 (a * d + 1) ≤ padicValNat 7 (b * c + 1) ∧
      padicValNat 7 (b * c + 1) < padicValNat 7 (c * d + 1) ∧
      0 < padicValNat 5 (a * b + 1) ∧ padicValNat 5 (a * b + 1) = padicValNat 5 (c * d + 1) ∧
      padicValNat 5 (c * d + 1) < padicValNat 5 (a * d + 1) ∧
      padicValNat 5 (a * d + 1) = padicValNat 5 (b * c + 1) ∧
      padicValNat 5 (b * c + 1) < padicValNat 5 (a * c + 1) ∧
      padicValNat 5 (a * c + 1) < padicValNat 5 (b * d + 1)) :
    let k := padicValNat 5 (a * d + 1) - padicValNat 5 (a * b + 1)
    (d : ℝ) < 103 / 100 * (5 : ℝ) ^ (2 * k) ∧ (b : ℝ) < 103 / 100 * (5 : ℝ) ^ k :=
  sDiophantine_quadruple_caseIII_bounds (p := 7) (q := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) hab hbc hcd hS hcase

#print axioms sDiophantine_quadruple_caseIII_bounds

end MetaMathlibExt
