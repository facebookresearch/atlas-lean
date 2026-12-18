/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Main
public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Modulus
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Correctness of the AKS test

The AKS test accepts exactly the primes (Agrawal, Kayal and Saxena, Theorem 4.1).

A prime `p` passes every step: it is not a perfect power, no `a` with `2 ≤ a ≤ p - 1` shares a
factor with it, and each congruence holds because `(X + a) ^ p = X ^ p + a` in `(ZMod p)[X]`
(Lemma 2.1 of the paper); this is Lemma 4.2. Conversely, if `n` passes, every prime factor of
`n` other than `n` exceeds `r = aksR n` by the small-factor step, so either `n` is prime or `n`
is coprime to `r` and its least prime factor exceeds `r`; the order bound on `r`
(`size_sq_lt_orderOf`, from the choice of `r` in Lemma 4.3) and the main theorem
(`eq_prime_pow_of_congruences`, Lemmas 4.4 to 4.9) then make `n` a prime power, hence prime
since it is not a perfect power.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Theorem 4.1 and its proof.
-/

public section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

/- A prime is not a perfect power. -/
private theorem not_isPerfectPower_of_prime {p : ℕ} (hp : p.Prime) : ¬IsPerfectPower p := by
  rintro ⟨a, b, hb, h⟩
  have := hp.pow_eq_iff.1 h
  omega

/- A prime `p` shares no factor with any `a` in `[2, p - 1]`. -/
private theorem not_hasSmallFactor_of_prime {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ¬HasSmallFactor p r := by
  rintro ⟨a, ha, hgcd⟩
  rw [Finset.mem_Icc] at ha
  have hcop : Nat.Coprime p a :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [Nat.gcd_comm, hcop.gcd_eq_one] at hgcd
  exact lt_irrefl _ hgcd

/- For a prime `p`, `(X + a) ^ p = X ^ p + a` in `(ZMod p)[X]` (Frobenius), so every AKS
congruence holds (AKS, Lemma 2.1). -/
private theorem congHolds_of_prime {p : ℕ} (hp : p.Prime) (r a : ℕ) : CongHolds p r a := by
  have := Fact.mk hp
  unfold CongHolds
  rw [add_pow_char, ← C_pow, ZMod.pow_card]

/- If the small-factor step passes, every prime factor `q < n` of `n` exceeds `r`. -/
private theorem lt_of_not_hasSmallFactor {n r q : ℕ} (h : ¬HasSmallFactor n r) (hq : q.Prime)
    (hqn : q ∣ n) (hlt : q < n) : r < q := by
  refine lt_of_not_ge fun hle => h ⟨q, Finset.mem_Icc.2 ⟨hq.two_le, by omega⟩, ?_⟩
  rw [Nat.gcd_eq_left hqn]
  exact hq.one_lt

/-- **Correctness of the AKS primality test.** Let $n$ be a natural number with $s$ binary digits,
and let $r$ be the least $r$ with $2 \le r \le s^5 + 3$ such that $n^k \bmod r \ne 1$ for every $k$
with $1 \le k \le s^2$ (or $s^5 + 4$ if there is none). Then $n$ is prime if and only if $n \ge 2$;
$n$ is not of the form $a^b$ with $b \ge 2$; no $a$ with $2 \le a \le \min(r, n - 1)$ has
$\gcd(a, n) > 1$; and either $n \le r$, or $(X + a)^n$ and $X^n + a$ have the same remainder modulo
$X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$ for every $a$ with
$1 \le a \le \lfloor \sqrt{r s^2} \rfloor + 1$.

Source: derived here, adapting the proof of Theorem 4.1 of [M. Agrawal, N. Kayal and N. Saxena,
*PRIMES is in P* (pp. 785–789)][agrawal2004primes] to this form of the algorithm (p. 784). -/
theorem aksTest_iff_prime (n : ℕ) : aksTest n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [aksTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨hn, hpp⟩, hsf⟩, hcase⟩ := h
    set r := aksR n
    set p := n.minFac
    have hpprime : p.Prime := Nat.minFac_prime (by omega)
    by_cases hpn : p = n
    · exact hpn ▸ hpprime
    have hplt : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) hpn
    have hrp : r < p := lt_of_not_hasSmallFactor hsf hpprime (Nat.minFac_dvd n) hplt
    rcases hcase with hnr | hcong
    · omega
    have hcop : n.Coprime r := by
      refine Nat.coprime_of_dvd fun k hk hkn hkr => ?_
      have h1 : p ≤ k := Nat.minFac_le_of_dvd hk.two_le hkn
      have h2 : k ≤ r := Nat.le_of_dvd (by have := two_le_aksR n; omega) hkr
      omega
    have hord := size_sq_lt_orderOf (two_le_aksR n) hcop (isGoodModulus_aksR hn)
    obtain ⟨k, hk⟩ :=
      eq_prime_pow_of_congruences hn hpprime (Nat.minFac_dvd n) hrp hord hcong
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · simp at hk; omega
      · simp at hk; omega
    · exact absurd ⟨p, k, hk2, hk.symm⟩ hpp
  · intro hp
    simp [aksTest, hp.two_le, not_isPerfectPower_of_prime hp, not_hasSmallFactor_of_prime hp,
      congHolds_of_prime hp]

end Cslib.Algorithms.Lean.AKS
