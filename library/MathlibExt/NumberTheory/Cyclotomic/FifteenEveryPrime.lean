/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.NormNum

/-!
# Show that no prime detects irreducibility of the fifteenth cyclotomic polynomial

## References

* P. Garrett, [*Number theory exercises 05*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-ex-11-07-2011.pdf), exercise 05.3, p. 1.
-/

namespace Polynomial

private theorem unit_pow_four (u : (ZMod 15)ˣ) : u^4=1 := by revert u; decide +kernel

private lemma degrees {p : ℕ} [hp : Fact p.Prime] (h : ¬p ∣ 15) {g : (ZMod p)[X]}
    (hg : g ∣ cyclotomic 15 (ZMod p)) (hi : Irreducible g) : g.natDegree ∣ 4 := by
  have hc := hp.out.coprime_iff_not_dvd.mpr h
  rw [natDegree_of_dvd_cyclotomic_of_irreducible (f := 1) (p := p) (by simp) hc hg hi]
  exact orderOf_dvd_iff_pow_eq_one.mpr (unit_pow_four _)

/-- **Irreducible over the rationals, reducible modulo every prime.** The fifteenth
cyclotomic polynomial is irreducible over $\mathbb Q$. At $3,5$ it reduces to $\Phi_5^2$
and $\Phi_3^4$, respectively. Away from these primes every irreducible divisor has degree
dividing four, strictly below its full degree eight.

Source: posed as an exercise in P. Garrett, [*Number theory exercises 05*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-ex-11-07-2011.pdf), exercise 05.3, p. 1. The degree bound and the two ramified factorizations are derived here. -/
public theorem cyclotomic_fifteen_every_prime : Irreducible (cyclotomic 15 ℚ) ∧
    cyclotomic 15 (ZMod 3) = cyclotomic 5 (ZMod 3)^2 ∧
    cyclotomic 15 (ZMod 5) = cyclotomic 3 (ZMod 5)^4 ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ Irreducible (cyclotomic 15 (ZMod p))) ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬p ∣ 15 → ∀ g : (ZMod p)[X], g ∣ cyclotomic 15 (ZMod p) →
      Irreducible g → g.natDegree ∣ 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h₃ : cyclotomic 15 (ZMod 3) = cyclotomic 5 (ZMod 3)^2 :=
    cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod 3) (p := 3) (n := 5) (by decide)
  have h₅ : cyclotomic 15 (ZMod 5) = cyclotomic 3 (ZMod 5)^4 :=
    cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod 5) (p := 5) (n := 3) (by decide)
  refine ⟨cyclotomic.irreducible_rat (by decide), h₃, h₅, ?_, fun _ _ h _ hg hi ↦ degrees h hg hi⟩
  intro p hp H
  by_cases h : p ∣ 15
  · have hm : p ∣ 3*5 := h
    rcases hp.out.dvd_mul.mp hm with hp₃ | hp₅
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hp₃
      rw [h₃,pow_two] at H
      have hn := (H.isUnit_or_isUnit rfl).elim id id
      exact (not_isUnit_of_natDegree_pos _ (by rw [natDegree_cyclotomic]; decide +kernel)) hn
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 5)).mp hp₅
      rw [h₅,show 4=2+2 by decide,pow_add] at H
      have hn := (H.isUnit_or_isUnit rfl).elim id id
      rw [pow_two] at hn
      have hu := isUnit_of_mul_isUnit_left hn
      exact (not_isUnit_of_natDegree_pos _ (by rw [natDegree_cyclotomic]; decide +kernel)) hu
  · have hd := degrees h (dvd_refl _) H
    rw [natDegree_cyclotomic,show Nat.totient 15 = 8 by decide +kernel] at hd
    omega

end Polynomial
