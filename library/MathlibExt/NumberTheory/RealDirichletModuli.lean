/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Moduli with only real Dirichlet characters

Character separation detects whether every unit squares to one. Applying the prime-power
values of the Carmichael function restricts the level to a divisor of twenty-four.

## References

* N. Elkies, Harvard Math 229 (Spring 2021), *Primes in arithmetic progressions: Dirichlet
  characters and L-functions*, Exercise 6, p. 10,
  <https://people.math.harvard.edu/~elkies/M229.20/dirichlet.pdf>.
-/

namespace DirichletCharacter

open ArithmeticFunction

private lemma lambda24 : carmichael 24 = 2 := by
  rw [show 24 = 2^3 * 3 by decide, carmichael_mul (by decide),
    carmichael_two_pow_of_ne_two (by decide), carmichael_of_prime Nat.prime_three]; decide

private lemma level {q : ℕ} (h : carmichael q ∣ 2) : q ∣ 24 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hk
  rcases k with _ | k
  · simp
  have hpd : p ∣ q := (dvd_pow_self p (by omega : k+1 ≠ 0)).trans hk
  have hl := (carmichael_dvd hpd).trans h; rw [carmichael_of_prime hp] at hl
  have hp3 : p ≤ 3 := by have := Nat.le_of_dvd (by decide : 0 < 2) hl; omega
  rcases hp.eq_two_or_odd with h2 | hodd
  · subst p
    by_cases hb : k+1 ≤ 3
    · exact (pow_dvd_pow 2 hb).trans (by decide : 2^3 ∣ 24)
    · have h16 := (carmichael_dvd (((pow_dvd_pow 2 (by omega : 4 ≤ k+1))).trans hk)).trans h
      rw [carmichael_two_pow_of_ne_two (by decide : 4 ≠ 2)] at h16; contradiction
  · have hp2 := hp.two_le
    have h3 : p = 3 := by omega
    subst p
    by_cases hb : k = 0
    · subst k; decide
    · have h9 := (carmichael_dvd ((pow_dvd_pow 3 (by omega : 2 ≤ k+1)).trans hk)).trans h
      rw [carmichael_pow_of_prime_ne_two 2 Nat.prime_three (by decide),
        Nat.totient_prime_pow_succ Nat.prime_three] at h9; contradiction

/-- **Moduli for which every Dirichlet character is real.**
For a positive integer $q$, every complex Dirichlet character modulo $q$ takes only the
values $0,1,-1$ on $\mathbb Z/q\mathbb Z$ if and only if $q$ divides $24$. The value on
any nonunit residue is zero by convention.

Source: posed as an exercise in N. Elkies, *Primes in arithmetic progressions: Dirichlet characters
and L-functions*,
Exercise 6, p. 10, <https://people.math.harvard.edu/~elkies/M229.20/dirichlet.pdf>.
The proof via the exponent of the unit group is derived here. -/
public theorem all_real_iff_dvd_twenty_four (q : ℕ) (hq : 0 < q) :
    (∀ χ : DirichletCharacter ℂ q, ∀ a : ZMod q, χ a = 0 ∨ χ a = 1 ∨ χ a = -1) ↔ q ∣ 24 := by
  have : NeZero q := ⟨hq.ne'⟩
  have equiv : (∀ u : (ZMod q)ˣ, u^2 = 1) ↔ carmichael q ∣ 2 := by
    rw [carmichael_eq_exponent hq.ne', Monoid.exponent_dvd_iff_forall_pow_eq_one]
  constructor
  · intro H; apply level; apply equiv.mp; intro u; by_contra hu
    have ha : ((u.val)^2) ≠ 1 := fun h ↦ hu (Units.ext (by simpa using h))
    obtain ⟨χ,hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ ha
    apply hχ; rw [map_pow]
    rcases H χ u with h₀ | h₁ | h₂
    · exact False.elim ((isUnit_iff_ne_zero.mp (u.isUnit.map χ)) h₀)
    · simp [h₁]
    · simp [h₂]
  · intro hd χ a
    by_cases ha : IsUnit a
    · have h := equiv.mpr ((carmichael_dvd hd).trans (by rw [lambda24])) ha.unit
      have h' : χ a ^ 2 = 1 := by
        rw [← map_pow, ← ha.unit_spec]; simpa using congrArg χ (congrArg Units.val h)
      exact Or.inr ((sq_eq_one_iff).mp h')
    · exact Or.inl (χ.map_nonunit ha)

end DirichletCharacter
