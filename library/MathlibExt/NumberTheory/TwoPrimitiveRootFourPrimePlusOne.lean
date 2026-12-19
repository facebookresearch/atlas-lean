/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Two is a primitive root at primes of the form four times a prime plus one

## References

* F. Lemmermeyer, [*Elementary Number Theory*, final solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/ntfa.pdf),
  Spring 2006, problem 7 and its extra-credit solution, p. 2.
-/

namespace MetaMathlibExt

/-- **Two generates the nonzero residues at primes four times a prime plus one.**
Let $p$ and $q$ be rational primes satisfying $p=4q+1$. In the field of residues modulo $p$,
$2$ is not a square and has multiplicative order $4q$.

Source: F. Lemmermeyer, [*Elementary Number Theory*, final solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/ntfa.pdf),
problem 7, p. 2, proves nonresiduosity and, in the worked extra-credit part, the exact order. -/
public theorem two_primitive_root_four_prime_plus_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : p = 4 * q + 1) : ¬ IsSquare (2 : ZMod p) ∧ orderOf (2 : ZMod p) = 4 * q := by
  let : Fact p.Prime := ⟨hp⟩
  have hq2 : q≠2 := by rintro rfl; subst p; exact (by decide : ¬ Nat.Prime 9) hp
  have hqodd := hq.eq_two_or_odd.resolve_left hq2
  have hqpos := hq.two_le
  have ns : ¬ IsSquare (2:ZMod p) := fun h ↦ by
    rcases (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mp h with h|h <;> omega
  refine ⟨ns,?_⟩
  have nz : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0; rw [Ne,ZMod.natCast_eq_zero_iff]; intro h
    have := Nat.le_of_dvd (by decide : 0<2) h; omega
  let o := orderOf (2:ZMod p)
  have hdiv : o ∣ 4*q := (show p-1=4*q by omega) ▸ ZMod.orderOf_dvd_card_sub_one nz
  have hhalf : ¬ o ∣ 2*q := by
    intro h; apply ns; apply (ZMod.euler_criterion p nz).mpr
    rw [show p/2=2*q by omega]; exact orderOf_dvd_iff_pow_eq_one.mp h
  have hfour : ¬ o ∣ 4 := by
    intro h; have h' : (2:ZMod p)^4=1 := orderOf_dvd_iff_pow_eq_one.mp h
    have H : ((15:ℕ):ZMod p)=0 := by linear_combination (norm := ring) h'
    have hd := (ZMod.natCast_eq_zero_iff ..).mp H
    rcases hp.dvd_mul.mp (show p ∣ 3*5 from hd) with h|h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hdiv
  rcases (Nat.dvd_prime hq).mp hb with rfl|rfl
  · simp only [mul_one] at hab; exact False.elim (hfour (hab ▸ ha))
  · have hh : a=1 ∨ a=2 ∨ a=4 := by
      obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp ha
      interval_cases k <;> decide
    rcases hh with rfl|rfl|rfl
    · rw [one_mul] at hab; exact False.elim (hhalf (hab ▸ dvd_mul_left ..))
    · exact False.elim (hhalf (hab ▸ dvd_refl _))
    · exact hab.symm

end MetaMathlibExt
