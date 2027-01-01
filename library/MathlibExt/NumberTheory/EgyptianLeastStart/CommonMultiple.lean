/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Changes in the common denominator

For positive height `N`, fix the largest power of two at most `N` and adjoin successive
initial segments by least common multiple. At a strict change with new index at most
`N`, that index is an odd prime power and the quotient of the moduli is its prime base.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

variable {N u v n p : ℕ}

/-- The lcm of the integers from one to `u` and the power `2^(log₂ N)`, with the
base-two logarithm rounded down as in `Nat.log`. -/
def modulus (N u : ℕ) : ℕ := Nat.lcm (2 ^ Nat.log 2 N) (Nat.lcmUpto u)

/-- The modulus is positive by `Nat.lcm_pos` and `Nat.lcmUpto_pos`. -/
lemma modulus_pos (N u : ℕ) : 0 < modulus N u :=
  Nat.lcm_pos (by positivity) (Nat.lcmUpto_pos _)

/-- The first modulus is a power of two by `Nat.lcm_eq_left`. -/
lemma modulus_one (N : ℕ) : modulus N 1 = 2 ^ Nat.log 2 N := by
  apply Nat.lcm_eq_left
  simp [Nat.lcmUpto]

/-- The divisibility of moduli at increasing indices follows from
`Nat.lcmUpto_dvd_lcmUpto`. -/
lemma modulus_dvd (h : u ≤ v) : modulus N u ∣ modulus N v :=
  Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
    ((Nat.lcmUpto_dvd_lcmUpto h).trans (Nat.dvd_lcm_right _ _))

/-- Each positive integer through `u` divides `Nat.lcmUpto u`, by `Finset.dvd_lcm`. -/
lemma dvd_lcmUpto (hn : 0 < n) (hu : n ≤ u) : n ∣ Nat.lcmUpto u :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hn, hu⟩)

/-- A dyadic multiple of a positive divisor of `Nat.lcmUpto u` divides the modulus provided
the multiple does not exceed the positive height `N`. -/
lemma dyadic_mul_dvd_modulus {j : ℕ} (hn : 0 < n) (hd : n ∣ Nat.lcmUpto u)
    (hN : 2 ^ j * n ≤ N) : 2 ^ j * n ∣ modulus N u := by
  have hx : 0 < 2 ^ j * n := by positivity
  apply (Nat.factorization_prime_le_iff_dvd hx.ne' (modulus_pos _ _).ne').mp
  intro p hp
  rw [modulus, Nat.factorization_lcm (by positivity) (Nat.lcmUpto_ne_zero u),
    Finsupp.sup_apply]
  by_cases h : p = 2
  · subst p
    apply le_sup_of_le_left
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self,
      smul_eq_mul, mul_one]
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.le_of_dvd hx ((hp.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl)).trans hN
  · apply le_sup_of_le_right
    rw [Nat.factorization_mul (by positivity) hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun hdiv =>
        h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv))),
      zero_add]
    exact (Nat.factorization_le_iff_dvd hn.ne' (Nat.lcmUpto_ne_zero u)).mpr hd p

/-- For `Finset.lcm_dvd` the only new divisibility test at the next stage is `u+1`. -/
private lemma next_dvd {m : ℕ} (hm : modulus N u ∣ m) (hn : u + 1 ∣ m) :
    modulus N (u + 1) ∣ m := by
  refine Nat.lcm_dvd ((Nat.dvd_lcm_left _ _).trans hm) (Finset.lcm_dvd ?_)
  intro i hi
  obtain ⟨hl, hh⟩ := mem_Icc.mp hi
  change i ∣ m
  rcases eq_or_lt_of_le hh with rfl | hi
  · exact hn
  · exact (dvd_lcmUpto hl (Nat.le_of_lt_succ hi)).trans ((Nat.dvd_lcm_right _ _).trans hm)

/-- At a strict change through height `N` from index `u`, the next index is a power
of an odd prime `p`. The quotient of the moduli is `p`, and removing the next index from
the larger modulus leaves a cofactor prime to `p`, using `Nat.factorization_lcm` and
`Nat.factorization_lcmUpto`. -/
theorem modulus_change (hN : u + 1 ≤ N)
    (h : modulus N (u + 1) ≠ modulus N u) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (∃ k : ℕ, u + 1 = p ^ k) ∧
      modulus N (u + 1) / modulus N u = p ∧ ¬p ∣ modulus N (u + 1) / (u + 1) := by
  have hd : modulus N u ∣ modulus N (u + 1) := modulus_dvd (Nat.le_succ _)
  have hn : ¬u + 1 ∣ modulus N u :=
    fun he => h (Nat.dvd_antisymm (next_dvd (dvd_refl _) he) hd)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.succ_ne_zero u)
    (modulus_pos N u).ne'] at hn
  push Not at hn
  obtain ⟨p, hp, hlt⟩ := hn
  let k := (modulus N u).factorization p
  have hpow : p ^ (k + 1) ∣ u + 1 :=
    (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hlt
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hpow
  have hbad : ¬p ^ (k + 1) ∣ modulus N u := by
    rw [hp.pow_dvd_iff_le_factorization (modulus_pos N u).ne']
    exact Nat.not_succ_le_self k
  have ho : p ≠ 2 := by
    rintro rfl
    exact hbad ((pow_dvd_pow 2 (Nat.le_log_of_pow_le (by decide) (hle.trans hN))).trans
      (Nat.dvd_lcm_left _ _))
  have he : u + 1 = p ^ (k + 1) := by
    by_contra hne
    have hu' : p ^ (k + 1) ≤ u := by omega
    exact hbad ((dvd_lcmUpto (pow_pos hp.pos _) hu').trans (Nat.dvd_lcm_right _ _))
  refine ⟨p, hp, ho, ⟨k + 1, he⟩, ?_, ?_⟩
  · symm
    apply (hp.dvd_iff_eq ?_).mp
    · rw [Nat.div_dvd_iff_dvd_mul hd (modulus_pos _ _)]
      apply next_dvd (dvd_mul_right _ _)
      rw [he, pow_succ]
      exact mul_dvd_mul_right ((hp.pow_dvd_iff_le_factorization
        (modulus_pos N u).ne').mpr le_rfl) _
    · intro hq
      apply h
      rw [← Nat.mul_div_cancel' hd, hq, mul_one]
  · have hi : u + 1 ∣ modulus N (u + 1) :=
      (dvd_lcmUpto (Nat.succ_pos _) le_rfl).trans (Nat.dvd_lcm_right _ _)
    rw [Nat.dvd_div_iff_mul_dvd hi, he, ← pow_succ,
      hp.pow_dvd_iff_le_factorization (modulus_pos _ _).ne', modulus,
      Nat.factorization_lcm (by positivity) (Nat.lcmUpto_ne_zero _), Finsupp.sup_apply,
      Nat.factorization_lcmUpto _ hp, Nat.log_pow hp.one_lt,
      Nat.factorization_eq_zero_of_not_dvd (fun hdiv =>
        ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv))),
      zero_sup]
    omega

end MathlibExt.NumberTheory.EgyptianLeastStart
