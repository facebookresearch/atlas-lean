/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.OddDescent
public import MathlibExt.NumberTheory.EgyptianLeastStart.CommonMultiple
public import MathlibExt.NumberTheory.EgyptianLeastStart.CorrectionScale

/-!
# Keeping the selections disjoint during descent

At height at least `100t`, the modulus is unchanged at offers because each offer index
has two different prime divisors. The odd part identifies a filler, and the least
index of divisibility identifies a correction.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

variable {t N u v n : ℕ}

/-- Allowed denominators at index `u` for start `t` and height `N`. These are dyadic
multiples in `(2t,4t]` of the offer index `u`, or integers in `(100t,N]` dividing the
modulus at `u` but failing to divide it at `u-1`. -/
def Pool (t N u n : ℕ) : Prop :=
  (Offer t u ∧ 2 * t < n ∧ n ≤ 4 * t ∧ ∃ j : ℕ, n = 2 ^ j * u) ∨
  (100 * t < n ∧ n ≤ N ∧ n ∣ modulus N u ∧ ¬n ∣ modulus N (u - 1))

/-- Cancel a power of two against the odd offer index using
`Nat.Coprime.dvd_of_dvd_mul_left`. -/
private lemma divides_odd_part (h : Offer t u) {j : ℕ} (hd : u ∣ 2 ^ j * v) : u ∣ v := by
  have hm := h.2
  have hc := Nat.coprime_two_right.mpr (show Odd u from Nat.odd_iff.mpr (by omega))
  exact (hc.pow_right j).dvd_of_dvd_mul_left hd

/-- A denominator is allowed at most at one index for fixed start and height. -/
theorem pool_unique (t N u v n : ℕ) (hu : Pool t N u n) (hv : Pool t N v n) : u = v := by
  rcases hu with ⟨ho, _, h4, i, hi⟩ | ⟨h100, _, hd, hnd⟩ <;>
    rcases hv with ⟨ho', _, h4', j, hj⟩ | ⟨h100', _, hd', hnd'⟩
  · exact Nat.dvd_antisymm
      (divides_odd_part ho ((hi.symm.trans hj) ▸ dvd_mul_left u (2 ^ i)))
      (divides_odd_part ho' ((hj.symm.trans hi) ▸ dvd_mul_left v (2 ^ j)))
  · omega
  · omega
  · rcases lt_trichotomy u v with h | h | h
    · exact (hnd' (hd.trans (modulus_dvd (by omega)))).elim
    · exact h
    · exact (hnd (hd'.trans (modulus_dvd (by omega)))).elim

/-- Above index one, with `N ≥ 100t`, each allowed denominator lies in `(t,N]`,
avoids `(4t,100t]`, and is not a power of two. -/
theorem pool_bounds (hN : 100 * t ≤ N) (hu : 1 < u) (h : Pool t N u n) :
    t < n ∧ n ≤ N ∧ (n ≤ 4 * t ∨ 100 * t < n) ∧ ¬∃ j : ℕ, n = 2 ^ j := by
  rcases h with ⟨ho, hl, hh, i, hi⟩ | ⟨hl, hh, _, hnd⟩
  · refine ⟨by omega, by omega, Or.inl hh, ?_⟩
    rintro ⟨j, hj⟩
    have hd : u ∣ 2 ^ j * 1 := by rw [mul_one, ← hj, hi]; exact dvd_mul_left _ _
    exact hu.not_ge (Nat.le_of_dvd Nat.one_pos (divides_odd_part ho hd))
  · refine ⟨by omega, hh, Or.inr hl, ?_⟩
    rintro ⟨j, rfl⟩
    exact hnd ((pow_dvd_pow 2 (Nat.le_log_of_pow_le (by decide) hh)).trans
      (Nat.dvd_lcm_left _ _))

/-- At an offer from `u+1` with `N ≥ 100t`, the two successive moduli coincide and
the pool contains a divisor of the lower modulus in `(2t,4t]`. -/
theorem filler (hN : 100 * t ≤ N) (ho : Offer t (u + 1)) :
    modulus N (u + 1) = modulus N u ∧
      ∃ n, Pool t N (u + 1) n ∧ n ∣ modulus N u ∧ 2 * t < n ∧ n ≤ 4 * t := by
  have ⟨ht, hm⟩ := ho
  have he : modulus N (u + 1) = modulus N u := by
    by_contra h
    obtain ⟨p, hp, _, ⟨k, hk⟩, _, _⟩ := modulus_change (by omega) h
    have h3 : 3 ∣ p ^ k := by rw [← hk]; omega
    have h5 : 5 ∣ p ^ k := by rw [← hk]; omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    have hp5 : Nat.Prime 5 := by decide
    have := (Nat.prime_dvd_prime_iff_eq hp5 hp).mp (hp5.dvd_of_dvd_pow h5)
    omega
  obtain ⟨j, hl, hh⟩ := dyadic_multiple (Nat.succ_pos u) (show u + 1 ≤ 2 * t by omega)
  have hh' : 2 ^ j * (u + 1) ≤ 4 * t := hh.trans (by omega)
  refine ⟨he, _, Or.inl ⟨ho, hl, hh', j, rfl⟩, ?_, hl, hh'⟩
  rw [← he]
  exact dyadic_mul_dvd_modulus (Nat.succ_pos _) (dvd_lcmUpto (Nat.succ_pos _) le_rfl)
    (by omega)

end MathlibExt.NumberTheory.EgyptianLeastStart
