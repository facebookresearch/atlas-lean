/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Prime counting in a residue class

This file defines the inclusive finite count of primes in one residue class.
-/

@[expose] public section

namespace Nat

/-- **Prime counting in a residue class.** For natural numbers $X$, $q$ and $a$, $\pi(X; q, a)$ is
the number of primes $p \le X$ with $p \equiv a \pmod q$. The modulus $q = 1$ is allowed, and for
$q = 0$ the congruence means $p = a$. -/
def primeCountingMod (X q a : ℕ) : ℕ :=
  ((X.primesLE.filter fun p => p ≡ a [MOD q]).card)

/-- **Prime counting modulo one.** For all natural numbers $X$ and $a$, the number $\pi(X; 1, a)$
of primes $p \le X$ with $p \equiv a \pmod 1$ equals $\pi(X)$, the number of primes $p \le X$.

Modulus one imposes no residue condition. -/
theorem primeCountingMod_one (X a : ℕ) :
    primeCountingMod X 1 a = Nat.primeCounting X := by
  unfold primeCountingMod
  have hfilter : (X.primesLE.filter fun p => p ≡ a [MOD 1]) = X.primesLE := by
    apply Finset.filter_true_of_mem
    intro p _
    simp [Nat.ModEq, Nat.mod_one]
  rw [hfilter, Nat.primesLE_card_eq_primeCounting]

/-- **Residue-class prime count as a filtered range.** For all natural numbers $n$, $q$ and $a$,
the number $\pi(n; q, a)$ of primes $p \le n$ with $p \equiv a \pmod q$ equals the number of
integers $p$ with $0 \le p \le n$ such that $p$ is prime and $p \equiv a \pmod q$. -/
theorem primeCountingMod_eq_card_filter_range (n q a : ℕ) :
    Nat.primeCountingMod n q a
      = ((Finset.range (n + 1)).filter
        fun p => Nat.Prime p ∧ Nat.ModEq q p a).card := by
  unfold Nat.primeCountingMod
  rw [Nat.primesLE_eq_filter_range, Finset.filter_filter]

end Nat

namespace MathlibExt.NumberTheory.PrimeCounting

-- The count and the real quotient lie between the same consecutive integers.
theorem abs_card_filter_range_mod_sub_div_le (N m b : ℕ) (hm : 0 < m) (hb : b < m) :
    |(((Finset.range N).filter (fun n ↦ n % m = b)).card : ℝ) - (N : ℝ) / m| ≤ 1 := by
  have hcount := Nat.count_modEq_card N hm b
  simp only [Nat.count_eq_card_filter_range, Nat.ModEq, Nat.mod_eq_of_lt hb] at hcount
  rw [hcount, Nat.cast_add, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · refine _root_.add_le_add Nat.cast_div_le ?_
    split <;> simp
  · have h : (N : ℝ) / m < (N / m : ℕ) + (1 : ℝ) := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)]
      exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (N / m))
    exact h.le.trans (add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) 1)

namespace BrunTitchmarsh

-- The two Brun–Titchmarsh sieves use the same primes away from the modulus and density 1/n.
def sievePrimes (z q : ℕ) : Finset ℕ :=
  (Finset.range (z + 1)).filter fun p ↦ p.Prime ∧ ¬p ∣ q

def sievePrimeProduct (z q : ℕ) : ℕ :=
  ∏ p ∈ sievePrimes z q, p

theorem primeFactors_sievePrimeProduct (z q : ℕ) :
    (sievePrimeProduct z q).primeFactors = sievePrimes z q :=
  Nat.primeFactors_prod fun _ hp ↦ (Finset.mem_filter.mp hp).2.1

theorem sievePrimeProduct_squarefree (z q : ℕ) : Squarefree (sievePrimeProduct z q) := by
  rw [sievePrimeProduct, ← primeFactors_sievePrimeProduct]
  exact Nat.squarefree_prod_primeFactors _

theorem prime_dvd_sievePrimeProduct (z q p : ℕ) (hp : p.Prime) :
    p ∣ sievePrimeProduct z q ↔ p ≤ z ∧ ¬p ∣ q := by
  have h := Nat.mem_primeFactors_of_ne_zero (p := p) (sievePrimeProduct_squarefree z q).ne_zero
  simpa only [primeFactors_sievePrimeProduct, sievePrimes, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, hp, true_and] using h.symm

theorem sievePrimeProduct_coprime (z q : ℕ) : (sievePrimeProduct z q).Coprime q := by
  apply Nat.coprime_of_dvd
  intro p hp hpP hpq
  exact (prime_dvd_sievePrimeProduct z q p hp).mp hpP |>.2 hpq

noncomputable def reciprocalNatHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp only [Nat.cast_mul, mul_inv]

noncomputable def sieveDensity : ArithmeticFunction ℝ :=
  ⟨reciprocalNatHom, by simp [reciprocalNatHom]⟩

theorem sieveDensity_apply (n : ℕ) : sieveDensity n = (n : ℝ)⁻¹ := rfl

theorem sieveDensity_isMultiplicative : sieveDensity.IsMultiplicative :=
  ⟨map_one reciprocalNatHom, fun {_ _} _ ↦ map_mul reciprocalNatHom _ _⟩

end BrunTitchmarsh

end MathlibExt.NumberTheory.PrimeCounting
