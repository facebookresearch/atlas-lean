/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Abundance
import Mathlib.Tactic.IntervalCases

/-!
# Admissible exponents in the absence of three

For an odd perfect number prime to three with at most ten prime
divisors, the Euler prime is one modulo twelve. Its successor divides
the divisor sum, so the Euler prime cannot be minus one modulo three.
At any prime divisor congruent to one modulo three, the length of
the geometric sum cannot be a multiple of three.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- A hypothetical odd perfect number prime to three with at most ten
prime divisors, together with an Euler prime and the corresponding
congruences from Euler's theorem. -/
structure Candidate (N E : ℕ) : Prop where
  odd : Odd N
  perfect : N.Perfect
  three : ¬3 ∣ N
  card : N.primeFactors.card ≤ 10
  mem : E ∈ N.primeFactors
  mod_four : E % 4 = 1
  exp_four : N.factorization E % 4 = 1
  others : ∀ p ∈ N.primeFactors, p ≠ E → Even (N.factorization p)

variable {N E p k j : ℕ} {s : Bool}

/-- Obtain the Euler prime of an odd perfect number prime to three
with at most ten prime divisors from `euler_odd_perfect_factorization`. -/
theorem candidate_of (ho : Odd N) (hp : N.Perfect) (ht : ¬3 ∣ N)
    (hc : N.primeFactors.card ≤ 10) : ∃ E, Candidate N E := by
  obtain ⟨E, he, h₁, h₂, h₃, _⟩ := euler_odd_perfect_factorization N ho hp
  exact ⟨E, ho, hp, ht, hc, he, h₁, h₂, h₃⟩

/-- Skipping up to three inadmissible exponents preserves any lower
bound on an admissible exponent. -/
theorem raise_le (hj : allowed s p j = true) (hk : k ≤ j) : raise s p k ≤ j := by
  unfold raise
  split_ifs <;> grind

/-- The adjusted lower exponent is at least the original one. -/
theorem le_raise (s : Bool) (p k : ℕ) : k ≤ raise s p k := by
  unfold raise
  split_ifs <;> omega

/-- A lower bound on an even integer can be rounded up to the next even value. -/
theorem even_lower {j k : ℕ} (hj : Even j) (hk : k ≤ j) : k + k % 2 ≤ j := by
  rw [Nat.even_iff] at hj
  omega

namespace Candidate

variable (h : Candidate N E)
include h

/-- All prime divisors of a candidate are at least five. -/
theorem five_le (hp : p ∈ N.primeFactors) : 5 ≤ p := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have ht : p ≠ 3 := by rintro rfl; exact h.three hd
  have he : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr h.odd) (even_iff_two_dvd.mpr hd)
  have := hp.two_le
  have := hp.eq_two_or_odd
  omega

/-- At every prime divisor of a candidate, three is absent from the geometric sum. -/
theorem three_geom (hp : p ∈ N.primeFactors) : ¬3 ∣ geom p (N.factorization p) := by
  intro hd
  have he := Nat.prime_three.dvd_mul.mp (hd.trans (geom_dvd_double h.perfect hp))
  exact h.three (he.resolve_left (by decide))

/-- The successor of a candidate's Euler prime divides the geometric sum there. -/
theorem succ_dvd : E + 1 ∣ geom E (N.factorization E) := by
  have hp := (Nat.prime_of_mem_primeFactors h.mem).two_le
  have he : geom E 1 = E + 1 := by
    rw [geom, ← Nat.geomSum_eq hp, Finset.sum_range_succ]
    simp [Nat.add_comm]
  rw [← he]
  have := h.exp_four
  apply geom_dvd hp
  omega

/-- The Euler prime of a candidate is one modulo twelve. -/
theorem euler_mod : E % 12 = 1 := by
  have h₀ : ¬3 ∣ E := fun hd => h.three (hd.trans (Nat.dvd_of_mem_primeFactors h.mem))
  have h₁ : ¬3 ∣ E + 1 := fun hd => h.three_geom h.mem (hd.trans h.succ_dvd)
  have h₂ := h.mod_four
  have h₃ : E % 3 = 1 := by omega
  have ht := Nat.mod_mod_of_dvd E (show 3 ∣ 12 by decide)
  have hf := Nat.mod_mod_of_dvd E (show 4 ∣ 12 by decide)
  have ha := Nat.mod_lt E (show 0 < 12 by decide)
  generalize E % 12 = a at ht hf ha ⊢
  rw [h₂] at hf
  rw [h₃] at ht
  interval_cases a <;> omega

/-- A prime divisor of a candidate outside residue class one modulo
twelve has even exponent. -/
theorem even_of_mod (hp : p ∈ N.primeFactors) (he : p % 12 ≠ 1) :
    Even (N.factorization p) :=
  h.others p hp (by rintro rfl; exact he h.euler_mod)

/-- The exponent of a prime divisor of a candidate passes the test provided the flag
forbidding odd exponents is set only away from the Euler prime. -/
theorem admissible (hp : p ∈ N.primeFactors) (hs : s = true → p ≠ E) :
    allowed s p (N.factorization p) = true := by
  have ht : ¬(p % 3 = 1 ∧ N.factorization p % 3 = 2) := by
    rintro ⟨h₁, h₂⟩
    have hm := geom_congr (Nat.prime_of_mem_primeFactors hp).two_le
      (show p ≡ 1 [MOD 3] from h₁) (N.factorization p)
    exact h.three_geom hp ((hm.dvd_iff dvd_rfl).mpr (by omega))
  by_cases he : p = E
  · subst p
    have hf : s = false := by cases s <;> simp_all
    simp [allowed, hf, h.euler_mod, h.exp_four]
    tauto
  have hv := Nat.even_iff.mp (h.others p hp he)
  simp [allowed, hv]
  tauto

/-- A candidate's prime divisor larger than five contributes a valid factor for the
interval test when the odd-exponent restriction is sound at this prime. -/
theorem factor (hp : p ∈ N.primeFactors) (hl : 5 < p) (hs : s = true → p ≠ E) :
    Factor s p (abundance N p) := by
  obtain ⟨ht, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  have he := ht.factorization_pos_of_dvd hn hd
  refine ⟨ht, hl, one_le_abundance N ht.two_le, ?_,
    abundance_lower ht.two_le (raise_le (h.admissible hp hs) he), abundance_upper N ht.two_le⟩
  have hu := abundance_lower ht.two_le (show 1 ≤ N.factorization p from he)
  rw [geom, ← Nat.geomSum_eq ht.two_le, Finset.sum_range_succ] at hu
  simpa [add_comm] using hu

end Candidate

end MetaMathlibExt.OddPerfectSupport
