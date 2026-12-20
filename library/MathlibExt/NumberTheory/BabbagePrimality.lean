/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Lucas

/-!
# Babbage's binomial criterion for primality

## References

* A. Granville, *Binomial coefficients modulo prime powers*, §4, manuscript p. 11.
-/

namespace Nat

/-- **Babbage's primality criterion.** An integer $n\ge2$ is prime if and only if
$\binom{n+m}{n}\equiv 1\pmod n$ for every $0\le m<n$.

Source: A. Granville, [*Binomial coefficients modulo prime powers*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville-ocr.pdf), §4, p. 11. -/
public theorem prime_iff_choose_add_modEq_one {n : ℕ} (hn : 2 ≤ n) :
    n.Prime ↔ ∀ m < n, (n + m).choose n ≡ 1 [MOD n] := by
  constructor
  · intro hp m hm
    have : Fact n.Prime := ⟨hp⟩
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hm, Nat.add_div_left _ hp.pos,
      Nat.div_eq_of_lt hm, Nat.div_self hp.pos] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := n) (n := n+m) (k := n))
  · intro h
    by_contra hnp
    let p := n.minFac
    have hp : p.Prime := minFac_prime (by omega)
    have hpn : p < n := lt_of_le_of_ne (minFac_le (by omega)) (fun e => hnp (e ▸ hp))
    obtain ⟨k, hk⟩ := minFac_dvd n
    have hkn : k < n := by nlinarith [hp.one_lt, show k ≠ 0 by rintro rfl; simp at hk; omega]
    have h₀ := h (p-1) (by omega)
    have h₁ := h p hpn
    have hp₀ := hp.pos
    have hidentity : (n+p).choose n = (k+1) * (n+(p-1)).choose n := by
      rw [Nat.choose_symm_add, Nat.choose_symm_add (a := n) (b := p-1)]
      have e : n = k * p := hk.trans (Nat.mul_comm _ _)
      simpa [← e, show n + (p-1) = n+p-1 by omega] using
        (Nat.choose_mul_add (m := k) (n := p) hp.ne_zero)
    rw [hidentity] at h₁
    have hmod : k + 1 ≡ 1 [MOD n] := by simpa using ((h₀.mul_left (k+1)).symm.trans h₁)
    have hz : k ≡ 0 [MOD n] := (Nat.ModEq.add_right_cancel' 1 (by simpa using hmod))
    have := Nat.eq_zero_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp hz) hkn
    rw [this, mul_zero] at hk
    omega

end Nat
