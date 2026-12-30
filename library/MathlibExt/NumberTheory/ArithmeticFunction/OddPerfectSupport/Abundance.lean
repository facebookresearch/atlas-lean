/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.ResidualState
public import MathlibExt.NumberTheory.EulerPrime
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.SZumkeller
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Abundance bounds for prime powers

For each prime divisor of a positive perfect number, divide the sum of
the corresponding prime powers by its largest power in the number. These
ratios have product two. Each ratio increases with the exponent and is
bounded above by the infinite geometric sum.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

variable {p k j N : ℕ}

/-- Clear the denominator in `geom` for `p ≥ 2`, by `Nat.geomSum_eq` and
`geom_sum_mul_of_one_le`. -/
theorem geom_mul (hp : 2 ≤ p) (k : ℕ) : geom p k * (p - 1) = p ^ (k + 1) - 1 := by
  rw [geom, ← Nat.geomSum_eq hp]
  exact geom_sum_mul_of_one_le (by omega) _

/-- For `p ≥ 2`, divisibility of lengths gives divisibility of geometric
sums, by `Nat.pow_sub_one_dvd_pow_sub_one`. -/
theorem geom_dvd (hp : 2 ≤ p) (h : j + 1 ∣ k + 1) : geom p j ∣ geom p k := by
  apply (Nat.mul_dvd_mul_iff_right (show 0 < p - 1 by omega)).mp
  rw [geom_mul hp, geom_mul hp]
  exact Nat.pow_sub_one_dvd_pow_sub_one p h

/-- The recurrence at `p ≥ 2` from `geom_sum_succ` and `Nat.geomSum_eq`. -/
theorem geom_next (hp : 2 ≤ p) (k : ℕ) : geom p (k + 1) = 1 + geom p k * p := by
  rw [geom, geom, ← Nat.geomSum_eq hp, ← Nat.geomSum_eq hp,
    geom_sum_succ (n := k + 1), Nat.mul_comm p, Nat.add_comm]

/-- At a base `p ≥ 2` congruent to one modulo `m`, the geometric quotient is
congruent to its length, by `Nat.ModEq.mul` and `Nat.ModEq.add`. -/
theorem geom_congr {m : ℕ} (hp : 2 ≤ p) (he : p ≡ 1 [MOD m]) (k : ℕ) :
    geom p k ≡ k + 1 [MOD m] := by
  induction k with
  | zero =>
    simp [geom, Nat.div_self (show 0 < p - 1 by omega)]
    rfl
  | succ k ih =>
    rw [geom_next hp]
    simpa [Nat.add_comm] using (Nat.ModEq.refl 1).add (ih.mul he)

/-- Abundance ratio for the power of `p` in `N`. -/
def abundance (N p : ℕ) : ℚ :=
  (geom p (N.factorization p) : ℚ) / (p ^ N.factorization p : ℕ)

/-- For `p ≥ 2` and `k ≤ N.factorization p`, the ratio at `k` is at
most the ratio in `N`, with the smaller denominator cleared. -/
theorem abundance_lower (hp : 2 ≤ p) (hk : k ≤ N.factorization p) :
    (geom p k : ℚ) ≤ abundance N p * (p ^ k : ℕ) := by
  have hp' : 0 < p := by omega
  have h : Monotone fun j => (geom p j : ℚ) / (p ^ j : ℕ) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [geom_next hp, pow_succ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℚ) p) j]
  exact (div_le_iff₀ (by positivity)).mp (h hk)

/-- Geometric upper bound for `p ≥ 2` with the denominator cleared. -/
theorem abundance_upper (N : ℕ) (hp : 2 ≤ p) :
    abundance N p * (↑(p - 1 : ℕ) : ℚ) ≤ p := by
  have hp' : 0 < p := by omega
  rw [abundance, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← Nat.cast_mul, geom_mul hp]
  exact_mod_cast (show p ^ (N.factorization p + 1) - 1 ≤ p * p ^ N.factorization p by
    rw [pow_succ', Nat.sub_le_iff_le_add]
    omega)

/-- The abundance ratio at any base `p ≥ 2` is at least one. -/
theorem one_le_abundance (N : ℕ) (hp : 2 ≤ p) : 1 ≤ abundance N p := by
  simpa [geom, Nat.div_self (show 0 < p - 1 by omega)] using
    (abundance_lower hp (Nat.zero_le (N.factorization p)))

/-- For a perfect number, the product in `sigma_one_prod_formulas`
is twice the number, here expressed with natural geometric quotients. -/
theorem prod_geom (hN : N.Perfect) :
    (∏ p ∈ N.primeFactors, geom p (N.factorization p)) = 2 * N := by
  have he := (sigma_one_prod_formulas N hN.2.ne').1
  rw [ArithmeticFunction.sigma_one_apply,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN] at he
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_prod, he]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  rw [geom, ← Nat.geomSum_eq h.two_le, Nat.cast_sum]
  simp only [Nat.cast_pow]
  exact geom_sum_eq (ne_of_gt (by exact_mod_cast h.one_lt)) _

/-- The product of the prime-power ratios of a perfect number is two,
by `prod_geom`, `Finset.prod_div_distrib` and `Nat.prod_primeFactors_pow_factorization`. -/
theorem prod_abundance (hN : N.Perfect) : ∏ p ∈ N.primeFactors, abundance N p = 2 := by
  simp only [abundance, Finset.prod_div_distrib, ← Nat.cast_prod, prod_geom hN,
    ← Nat.prod_primeFactors_pow_factorization hN.2.ne']
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by exact_mod_cast hN.2.ne')]

/-- The geometric quotient for a prime factor of a perfect number divides twice
the number by `Finset.dvd_prod_of_mem`. -/
theorem geom_dvd_double (hN : N.Perfect) (hp : p ∈ N.primeFactors) :
    geom p (N.factorization p) ∣ 2 * N := by
  rw [← prod_geom hN]
  exact Finset.dvd_prod_of_mem _ hp

/-- Every odd prime divisor of a divisor of twice a perfect number
lies in the support of that perfect number. -/
theorem supported_of_dvd (hN : N.Perfect) {x : ℕ} (hx : x ∣ 2 * N) :
    Supported N.primeFactors x := by
  intro p hp he
  rcases hp.dvd_mul.mp (he.trans hx) with hd | hd
  · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  exact Or.inr (hp.mem_primeFactors hd hN.2.ne')

end MetaMathlibExt.OddPerfectSupport
