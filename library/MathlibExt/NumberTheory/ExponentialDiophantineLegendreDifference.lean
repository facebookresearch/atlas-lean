/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import MathlibExt.NumberTheory.PrimePairPowSubPowEqSq

/-!
# Differences of prime powers which are squares

## References

* S. Choudhury and N. K. Sarma, [*On the Diophantine equations $(p+a)^x+p^y=z^2$ and
  $(p+a)^x-p^y=z^2$ where $p$ and $p+a$ are odd primes*](https://math.colgate.edu/~integers/aa87/aa87.pdf),
  INTEGERS 26 (2026), Article A87, Theorem 8, pp. 7–8.
-/

namespace MathlibExt.NumberTheory.ExponentialDiophantineWanted

open MetaMathlibExt.prime_pair_pow_sub_pow_eq_sq_iff

@[expose] public section

/-- **Theorem 8**: let `p ≡ -1 (mod 4)`, `p ≠ 3`, and
`p + a` be primes with `a ≡ 2 (mod 4)` (so `a > 0`),
`a ≡ ±1 (mod p)` and `(a/p) = -1`. Then the only
solutions of `(p + a)^x - p^y = z^2`, written
`(p + a)^x = p^y + z^2`, in non-negative integers are the
trivial `(0, 0, 0)` and `(1, 0, √(p + a - 1))` when
`p + a - 1` is a perfect square (a negative `z` gives the
same `z^2`); stated as an equivalence (both listed cases
are solutions).

Source: Shalini Choudhury and Naba Kanta Sarma, "On the
Diophantine Equations `(p+a)^x + p^y = z^2` and
`(p+a)^x - p^y = z^2` where `p` and `p+a` Are Odd
Primes", INTEGERS 26 (2026), Article A87, Theorem 8 (`integers-2026-A87-thm-8`). -/
theorem pow_sub_pow_eq_sq_iff_of_legendreSym (p a : ℕ)
    [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : p ≠ 3)
    (hpa : (p + a).Prime) (ha4 : a % 4 = 2)
    (hap : a % p = 1 ∨ a % p = p - 1)
    (hleg : legendreSym p a = -1) (x y z : ℕ) :
    (p + a) ^ x = p ^ y + z ^ 2 ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨
        (x = 1 ∧ y = 0 ∧ z ^ 2 = p + a - 1) := by
  have hp : p.Prime := Fact.out
  have hres : ((p + a : ℕ) : ZMod p) = -1 := by
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
    rcases hap with ha | ha
    · have hcast : (a : ZMod p) = 1 := by rw [← ZMod.natCast_mod a p, ha, Nat.cast_one]
      exact False.elim ((legendreSym.eq_neg_one_iff' p).mp hleg (hcast ▸ IsSquare.one))
    · rw [← ZMod.natCast_mod a p, ha, Nat.cast_sub hp.one_le, ZMod.natCast_self]; simp
  constructor
  · intro he
    by_cases hx : x = 0
    · subst x
      rw [pow_zero] at he
      have hy : y = 0 := by
        by_contra hy
        have := one_lt_pow₀ hp.one_lt hy
        omega
      subst y
      exact .inl ⟨rfl, rfl, by simpa using he⟩
    by_cases hy : y = 0
    · subst y
      rw [pow_zero] at he
      have hodd : Odd (p + a) := ⟨(p + a) / 2, by omega⟩
      obtain rfl := eq_one_of_pow_eq_one_add_sq hodd hpa.one_lt hx he
      rw [pow_one] at he
      exact .inr ⟨rfl, rfl, by omega⟩
    exact False.elim (hp3 (constraints_of_pow_sub_pow hpa (by omega) hp4 hres hx hy he).1)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hz⟩)
    · simp
    · simp only [pow_one, pow_zero, hz]; omega

end

end MathlibExt.NumberTheory.ExponentialDiophantineWanted
