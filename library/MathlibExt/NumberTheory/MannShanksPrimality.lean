/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.LinearCombination

/-!
# The Mann–Shanks primality criterion

## References

* A. Granville, *Binomial coefficients modulo prime powers*, §4, manuscript pp. 11–12.
-/

namespace Nat

private lemma not_dvd_choose_multiple (p t : ℕ) (hp : p.Prime) (ht : 0 < t) :
    ¬ p*t ∣ (p*t).choose p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.mul_comm p t, Nat.choose_mul_right hp.ne_zero, Nat.mul_dvd_mul_iff_left ht]
  have hp₀ := hp.pos
  have he : t*p - 1 = (t-1)*p + (p-1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [Nat.succ_mul, Nat.add_one_sub_one]; omega
  have hmod : (t*p-1) % p = p-1 := by rw [he]; simp [Nat.mod_eq_of_lt (by omega : p-1 < p)]
  have h₁ : (t*p-1).choose (p-1) ≡ 1 [MOD p] := by
    have hlt : p-1 < p := by have := hp.pos; omega
    simpa [hmod, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := t*p-1) (k := p-1))
  intro h
  exact hp.not_dvd_one (modEq_zero_iff_dvd.mp (h₁.symm.trans (modEq_zero_iff_dvd.mpr h)))

/-- **Mann–Shanks primality criterion.** An integer $n\ge3$ is prime if and only if
$m\mid\binom{m}{n-2m}$ for every nonnegative integer $m$ with $2m\le n$; a binomial coefficient
with lower index greater than its upper index is zero.

Source: A. Granville, [*Binomial coefficients modulo prime powers*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville-ocr.pdf), §4, pp. 11–12. -/
public theorem prime_iff_dvd_choose_sub_two_mul {n : ℕ} (hn : 3 ≤ n) :
    n.Prime ↔ ∀ m : ℕ, 2*m ≤ n → m ∣ m.choose (n-2*m) := by
  constructor
  · intro hp m hm
    rcases m with _ | m
    · simpa using (Nat.choose_eq_zero_of_lt (by omega : 0 < n))
    have hodd := hp.odd_of_ne_two (by omega)
    have hk : n - 2*(m+1) ≠ 0 := by intro h; obtain ⟨a, ha⟩ := hodd; omega
    obtain ⟨k, he⟩ := exists_eq_succ_of_ne_zero hk
    have hcop : (m+1).Coprime (k+1) := by
      apply coprime_iff_gcd_eq_one.mpr
      let g := (m+1).gcd (k+1)
      have ha : g ∣ m+1 := gcd_dvd_left ..
      have hb : g ∣ k+1 := gcd_dvd_right ..
      have hg : g ∣ n := by
        rw [show n = 2*(m+1) + (k+1) by omega]
        exact dvd_add (dvd_mul_of_dvd_right ha _) hb
      exact ((Nat.dvd_prime hp).mp hg).resolve_right fun e => by
        have := Nat.le_of_dvd (by omega : 0 < m+1) ha; omega
    rw [he]
    apply hcop.dvd_of_dvd_mul_right
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_right _ _
  · intro h
    by_contra hnp
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · have := h m (by omega)
      rw [show n-2*m=0 by omega, choose_zero_right] at this
      have := Nat.dvd_one.mp this; omega
    let p := n.minFac
    have hp : p.Prime := minFac_prime (by omega)
    have hpn : p < n := lt_of_le_of_ne (minFac_le (by omega)) (fun e => hnp (e ▸ hp))
    obtain ⟨q,hq⟩ := minFac_dvd n
    have hqo : Odd q := hodd.of_dvd_nat (Dvd.intro_left p hq.symm)
    obtain ⟨t, ht⟩ := hqo
    have htpos : 0 < t := by
      by_contra! hf
      have hzero : t = 0 := Nat.eq_zero_of_le_zero hf
      have hq1 : q = 1 := by simp [ht, hzero]
      rw [hq1, mul_one] at hq
      exact hpn.ne hq.symm
    have he : n = p + 2*(p*t) := by rw [hq, ht]; ring
    have hm := h (p*t) (by omega)
    rw [show n-2*(p*t) = p by omega] at hm
    exact not_dvd_choose_multiple p t hp htpos hm

end Nat
