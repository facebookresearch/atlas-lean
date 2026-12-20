/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Factor three special binomials by Aurifeuillian identities

## References

* P. Garrett, [*Factoring $x^n-1$: cyclotomic and Aurifeuillian polynomials*](https://www-users.cse.umn.edu/~garrett/m/number_theory/aurifeuillian.pdf), 16 March 2004, displayed Lucas–Aurifeuillian–Le Lasseur factorizations, p. 6.
-/

namespace Int

/-- **Lucas–Aurifeuillian–Le Lasseur factorizations.** The binomials $x^6+3^3$, $x^{10}-5^5$
and $x^{14}+7^7$ each have two factors exchanged by $x\mapsto-x$, in addition to the
familiar quadratic factor. The identities hold without dividing by that factor.

Source: P. Garrett, [*Factoring $x^n-1$: cyclotomic and Aurifeuillian polynomials*](https://www-users.cse.umn.edu/~garrett/m/number_theory/aurifeuillian.pdf), 16 March 2004, displayed Lucas–Aurifeuillian–Le Lasseur factorizations, p. 6. The polynomial identities are stated over any commutative ring. -/
public theorem aurifeuillian_factorizations {R : Type*} [CommRing R] (x : R) :
    (x^6 + 3^3 = (x^2+3) * (x^2+3*x+3) * (x^2-3*x+3)) ∧
    (x^10 - 5^5 = (x^2-5) * (x^4+5*x^3+15*x^2+25*x+25) *
      (x^4-5*x^3+15*x^2-25*x+25)) ∧
    x^14 + 7^7 = (x^2+7) * (x^6+7*x^5+21*x^4+49*x^3+147*x^2+343*x+343) *
      (x^6-7*x^5+21*x^4-49*x^3+147*x^2-343*x+343) := by
  exact ⟨by ring, by ring, by ring⟩

/-- **Separation of the two Aurifeuillian factors at three.** If $3\nmid x$, the integer
factors $x^2+3x+3$ and $x^2-3x+3$ are coprime. Thus their prime factors are disjoint.

Source: P. Garrett, [*Factoring $x^n-1$: cyclotomic and Aurifeuillian polynomials*](https://www-users.cse.umn.edu/~garrett/m/number_theory/aurifeuillian.pdf), 16 March 2004, displayed Lucas–Aurifeuillian–Le Lasseur factorizations, p. 6. Coprimality is derived here by taking their difference and reducing at
$2$ and $3$. -/
public theorem coprime_aurifeuillian_three {x : ℤ} (hx : ¬3 ∣ x) :
    IsCoprime (x ^ 2 + 3*x + 3) (x ^ 2 - 3*x + 3) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra! hn
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
  have h₁ := (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left _ _)
  have h₂ := (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right _ _)
  have hd : (p : ℤ) ∣ 2 * 3 * x := by convert dvd_sub h₁ h₂ using 1; ring
  have hprime := Nat.prime_iff_prime_int.mp hp
  have hodd (v : ℤ) : (v^2 + 3*v+3)%2 = 1 := by
    rw [Int.add_emod,Int.add_emod (v^2),pow_two,Int.mul_emod v,Int.mul_emod 3]
    rcases (by omega : v%2=0 ∨ v%2=1) with e|e <;> rw [e] <;> decide
  have hp3 (hh : (p : ℤ) ∣ (3 : ℤ)) : p = 3 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast hh)
  have hnot : ¬ (3 : ℤ) ∣ x^2 + 3*x + 3 := by
    intro H; apply hx; apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    convert dvd_sub (dvd_sub H (dvd_refl (3 : ℤ))) (dvd_mul_right 3 x) using 1; ring
  rcases hprime.dvd_mul.mp hd with h | h
  · rcases hprime.dvd_mul.mp h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h)
      have := hodd x; omega
    · obtain rfl := hp3 h; exact hnot h₁
  · have h3 : (p : ℤ) ∣ 3 := by
      have hh := dvd_add (h.trans (dvd_pow_self x (by decide : 2 ≠ 0))) (h.mul_left 3)
      convert dvd_sub h₁ hh using 1; ring
    obtain rfl := hp3 h3; exact hx h

end Int
