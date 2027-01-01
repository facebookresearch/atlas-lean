/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.ReducedCount
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.NumberField.RabinowitschPrimeValues
import MathlibExt.NumberTheory.QuadraticForms.EvenClassNumberOne
import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank
import Mathlib.Data.Nat.Squarefree

/-!
# Restrictions on a squarefree radicand of class number one

Genus theory first cuts the odd discriminants down to primes. The values at zero and one of
Rabinowitsch's polynomial then give a congruence modulo $24$.
-/

namespace MetaMathlibExt.StarkHeegner

open NumberField

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

private theorem prime_of_single_factor (hd : 1 < d) (hs : Squarefree d)
    (hc : d.primeFactors.card ≤ 1) : d.Prime := by
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hpm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdiv, by omega⟩
  have hcard : d.primeFactors.card = 1 := by
    have hpos := Finset.card_pos.mpr ⟨p, hpm⟩
    omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hdq := Nat.prod_primeFactors_of_squarefree hs
  rw [hq, Finset.prod_singleton] at hdq
  rw [← hdq]
  exact Nat.prime_of_mem_primeFactors (n := d) (hq ▸ Finset.mem_singleton_self q)

/-- **Restrictions above eleven.** If $d>11$ is squarefree and a quadratic field containing
$\sqrt{-d}$ has class number one, then $d$ is prime, $d\equiv19\pmod{24}$, and $(d+1)/4$ is prime.

Source: [J. Booher, *Modular curves and the class number one problem* (§1, Propositions 2–3 and
Theorems 4–5)][booher2014classone]. -/
public theorem prime_and_residue (hd : 11 < d) (hs : Squarefree d)
    (hdeg : Module.finrank ℚ K = 2) {x : K} (hx : x ^ 2 = -(d : K)) (hc : classNumber K = 1) :
    d.Prime ∧ d % 24 = 19 ∧ ((d + 1) / 4).Prime := by
  have hcount := (classNumber_eq_reduced_count (by omega) hs hdeg hx).symm.trans hc
  have hfund := isFundamentalDiscriminant_discr hdeg
  have hs' : Squarefree (-(d : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hs)
  have hD := discr_eq_of_sq_eq hdeg (m := -(d : ℤ)) (by simpa using hx) hs' (by omega)
  have h4 : d % 4 = 3 := by
    by_contra hn
    rw [ite_eq_right hn] at hcount
    rw [hD, ite_eq_right (by omega)] at hfund
    have he := (even_fundamental_class_number_one_iff (D := -4 * (d : ℤ))
      (by omega) ⟨-2 * (d : ℤ), by ring⟩ (by simpa only [neg_mul, mul_neg] using hfund)).mp hcount
    omega
  rw [ite_eq_left h4] at hcount
  have hgenus := card_primeFactors_sub_one_le_padicValNat_gaussClassNumber
    (D := -(d : ℤ)) ⟨by omega, Or.inl ⟨hs', by omega⟩⟩
  rw [hcount] at hgenus
  simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.padicValNat_def, multiplicity_one_right]
    at hgenus
  have hp : d.Prime := prime_of_single_factor (by omega) hs (by omega)
  let n := (d + 1) / 4
  have hn : 3 < n := by dsimp [n]; omega
  have hpn : d + 1 = 4 * n := by dsimp [n]; omega
  have hpoly := (rabinowitsch_prime_values hdeg hp hn.le hpn hx).mp hc
  have h0 : n.Prime := by simpa using hpoly 0 (by omega)
  have h1 : (n + 2).Prime := by simpa [Nat.add_comm] using hpoly 1 (by omega)
  have ha : ¬2 ∣ n := fun h ↦ by have he := Nat.dvd_prime h0 |>.mp h; omega
  have hb : ¬3 ∣ n := fun h ↦ by have he := Nat.dvd_prime h0 |>.mp h; omega
  have hc' : ¬3 ∣ n + 2 := fun h ↦ by have he := Nat.dvd_prime h1 |>.mp h; omega
  have hrem : n % 6 = 5 := by
    have hA : n % 6 % 2 = n % 2 := Nat.mod_mod_of_dvd n (by decide)
    have hB : n % 6 % 3 = n % 3 := Nat.mod_mod_of_dvd n (by decide)
    have hlt : n % 6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases he : n % 6 <;> omega
  exact ⟨hp, by omega, h0⟩

end MetaMathlibExt.StarkHeegner
