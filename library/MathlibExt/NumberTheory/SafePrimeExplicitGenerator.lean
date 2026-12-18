/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# An explicit primitive root up to sign at a safe prime

## References

* W. Stein, [*Elementary Number Theory: Primes, Congruences, and Secrets*](https://wstein.org/ent/ent.pdf#page=61),
  January 23, 2017, Proposition 3.2.4 and the paragraph following it, pp. 54–55.
-/

namespace ZMod

-- The four divisors of 2q bound the possible orders.
private theorem orderOf_safe_prime {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hp : p = 2 * q + 1)
    {a : ZMod p} (ha : a ≠ 0) :
    orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = q ∨ orderOf a = 2 * q := by
  have h := orderOf_dvd_of_pow_eq_one (pow_card_sub_one_eq_one ha)
  rw [show p - 1 = 2 * q by omega] at h
  obtain ⟨x, y, hx, hy, he⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hy with rfl | rfl <;> simp_all

/-- **A primitive root among $2$ and $-2$.** For every safe prime $p=2q+1$, one of the two
residues $2$ and $-2$ has order $p-1$ in the multiplicative group modulo $p$.

Source: W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=62),
January 23, 2017, §3.2.2, p. 55, first paragraph after Proposition 3.2.4. -/
public theorem two_or_neg_two_primitive_safe_prime {p q : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hp : p = 2 * q + 1) :
    IsPrimitiveRoot (2 : ZMod p) (p - 1) ∨ IsPrimitiveRoot (-2 : ZMod p) (p - 1) := by
  have hq₂ := hq.two_le
  have nz (j : ℕ) (hj : 0 < j) (hjp : j < p) : (j : ZMod p) ≠ 0 := by
    intro e; exact (not_le_of_gt hjp) (Nat.le_of_dvd hj ((ZMod.natCast_eq_zero_iff ..).mp e))
  have h₂ : (2 : ZMod p) ≠ 0 := nz 2 (by decide) (by omega)
  have h₃ : (3 : ZMod p) ≠ 0 := nz 3 (by decide) (by omega)
  have hneg : (-1 : ZMod p) ≠ 1 := fun h ↦ h₂ (by linear_combination -h)
  have long {a : ZMod p} (ha : a ≠ 0) (hsq : a ^ 2 ≠ 1) :
      orderOf a = q ∨ orderOf a = p - 1 := by
    rcases orderOf_safe_prime hq hp ha with h | h | h | h
    · exact (hsq (by rw [orderOf_eq_one_iff.mp h]; simp)).elim
    · exact (hsq (h ▸ pow_orderOf_eq_one a)).elim
    · exact Or.inl h
    · right; omega
  have H : (2 : ZMod p) ^ 2 ≠ 1 := fun h ↦ h₃ (by linear_combination h)
  rcases long h₂ H with h | h
  · have hodd : Odd q := by
      rcases hq.eq_two_or_odd with rfl | hodd
      · have E := h ▸ pow_orderOf_eq_one (2 : ZMod p)
        exact (H E).elim
      · exact Nat.odd_iff.mpr hodd
    have he : (2 : ZMod p) ^ q = 1 := h ▸ pow_orderOf_eq_one _
    rcases long (neg_ne_zero.mpr h₂) (by simpa using H : (-2 : ZMod p) ^ 2 ≠ 1) with hn | hn
    · have h' : (-2 : ZMod p) ^ q = 1 := hn ▸ pow_orderOf_eq_one _
      rw [hodd.neg_pow, he] at h'; exact (hneg h').elim
    · exact Or.inr (hn ▸ IsPrimitiveRoot.orderOf _)
  · exact Or.inl (h ▸ IsPrimitiveRoot.orderOf _)

end ZMod
