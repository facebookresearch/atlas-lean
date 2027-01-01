/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import MathlibExt.NumberTheory.FkPerfectNotIsDeficientFPerfectOfPrime
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.NearPerfectTwoPrimePower
public import MathlibExt.NumberTheory.OddPrimeDeficientPerfect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Near and deficient `F_k`-perfect numbers

Results from Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta, and Manjil P. Saikia,
"On Near `F_k`-Perfect and Deficient `F_k`-Perfect Numbers", *INTEGERS* 25 (2025),
Article A86 (<https://math.colgate.edu/~integers/z86/z86.pdf>).

## Main statements

* `isKLDeficientPerfect_prime_pow_two_iff`: for a prime `p`, the prime power `p ^ a` is
  `[2,ℓ]`-deficient-perfect exactly when `p = 2`, `a = 1` and `ℓ = 1`. Reducing the
  divisor-sum equation modulo `p ^ 2` excludes every exponent `a ≥ 2`, and at `a = 1` the
  equation gives `ℓ * p = 2`. The weaker form that also allows `a = 2` is
  `isKLDeficientPerfect_prime_pow_two_imp` (Theorem 3, corrected by the solution `2` of
  Corollary 1).
* `klDeficientPerfectWith_one_prime_pow_iff`: the prime power `p ^ a` is
  `[1,ℓ]`-deficient-perfect with divisor `d` if and only if `p = 2`, `ℓ = 1`, `d = 1` and
  `a ≥ 1`. This is the `k = 1` part of Theorem 5.
* `not_isKLNearPerfect_of_prime`: for `1 ≤ ℓ`, no prime is `[k,ℓ]`-near-perfect: its only
  proper divisor is `1`, which leaves `ℓ * p = 0` (Proposition 2).
* `isKLNearPerfect_one_two_mul_prime_pow`: `18` is `[1,1]`-near-perfect, and for an odd prime
  `p` and `1 ≤ ℓ`, the only `[1,ℓ]`-near-perfect number of the form `2 * p ^ a` is `18`
  (Theorem 14, part 1).
* `not_isKLNearPerfect_two_mul_prime`: for `1 ≤ ℓ` and an odd prime `p`, `2 * p` is not
  `[k,ℓ]`-near-perfect (Theorem 6). The divisor sum factors as `(1 + 2 ^ k) * (1 + p ^ k)`, and
  for each proper divisor `1`, `2`, `p` the equation fails by parity or by divisibility by `p`.
* `not_isNearFPerfect_two_pow_mul_prime_pow`: for a prime `p` and even `b`, the number
  `2 ^ a * p ^ b` is not near `F`-perfect: no proper divisor `d` satisfies
  `σ₂(n) = n ^ 2 + d ^ 2 + 3 * n` (Theorem 15). Prime powers are excluded by the forward
  direction of `klNearPerfectWith_prime_pow_iff`. For odd `p` with both exponents positive, the four
  divisors `1`, `n / 2`, `n / p` and `n` force `n < 3 * p ^ 2`, leaving only `n = 2 * p ^ 2`,
  which is excluded by squeezing `d` between consecutive squares.
* `not_isNearFkPerfect_prime_pow_mul`: for `k > 1` and distinct odd primes `p₁` and `p₂`, no
  number `p₁ ^ a * p₂` is near `F_k`-perfect (Theorem 17). Its divisors are all odd and even in
  number, so `σₖ(n)` is even, while `n ^ k + d ^ k + 3 * n` is odd.
* `not_isDeficientFkPerfect_prod_primes`: for `k > 1` and a finite set `s` of odd primes,
  `∏ p ∈ s, p` is not deficient `F_k`-perfect (Theorem 21).
* `not_isDeficientFkPerfect_pow_mul_pow`: for `k > 1`, distinct odd primes `p₁` and `p₂` and
  exponents `a, b ≥ 1` with `a + b` odd or both `a` and `b` odd, the number `p₁ ^ a * p₂ ^ b` is
  not deficient `F_k`-perfect (Theorem 19). Every divisor is odd and the divisor count
  `(a + 1) * (b + 1)` is even, so `σₖ(n) + d ^ k` is odd while `n ^ k + 3 * n` is even.
* `prime_pow_not_fPerfect`: for a prime `p` and `a : ℕ`, `p ^ a` is neither deficient
  `F`-perfect nor near `F`-perfect (Theorem 1).
* `not_isDeficientFkPerfect_prime_pow_mul`: for `k > 1` and distinct odd primes `p₁` and `p₂`,
  no number `p₁ ^ a * p₂` is deficient `F_k`-perfect (Theorem 16). Its divisors are all odd and
  even in number, so `σₖ(n) + d ^ k` is odd while `n ^ k + 3 * n` is even.
* `klNearPerfectWith_prime_pow_iff`: for `k ≥ 1` and `ℓ ≥ 1`, the prime power `p ^ a` is
  `[k,ℓ]`-near-perfect with divisor `d` if and only if `2 ≤ a ≤ k`, `d = 1` and
  `ℓ = p ^ (k - a) * ∑ i ∈ Finset.range (a - 1), p ^ (i * k)`. This is Theorem 4, whose printed
  conclusion `a = k` is false in general.
* `not_isNearFkPerfect_pow_mul_pow`: for distinct odd primes `p₁`, `p₂` and exponents
  `a, b ≥ 1` with `a + b` odd or both odd, `p₁ ^ a * p₂ ^ b` is not near `F_k`-perfect for
  `k > 1`: every divisor is odd and, as `a` or `b` is odd, the divisor count `(a + 1) * (b + 1)`
  is even, so `σₖ` is even, while the near-perfect equation would force it to be odd
  (Theorem 20).

It also defines `IsKLNearPerfect`, `IsNearFPerfect` and `IsNearFkPerfect`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.FkPerfectWanted

private theorem sum_range_two_pow_add_one (a : ℕ) :
    (∑ i ∈ Finset.range a, 2 ^ i) + 1 = 2 ^ a := by
  simpa using geom_sum_mul_add (1 : ℕ) a

/-- For every prime `p`, `σₖ(p) = 1 + p ^ k`. -/
private theorem sigma_prime (k p : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma k p = 1 + p ^ k := by
  simp [ArithmeticFunction.sigma_apply, hp.sum_divisors, add_comm]

private theorem sigma_prime_pow_eq (p a k : ℕ) (hp : p.Prime) :
    (∑ e ∈ (p ^ a).divisors, e ^ k) = ∑ j ∈ Finset.range (a + 1), p ^ (j * k) := by
  rw [← ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply_prime_pow hp]

/-- The geometric sum with ratio `p ^ k`, with its first term split off. -/
private theorem geom_sum_peel (p k n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), p ^ (i * k))
      = p ^ k * (∑ i ∈ Finset.range n, p ^ (i * k)) + 1 := by
  simpa only [pow_mul'] using geom_sum_succ (x := p ^ k)

/-- A geometric sum with ratio `p ^ k` and at least one term is `1` modulo `p ^ k`. -/
private theorem geom_sum_modEq_one (p k n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), p ^ (i * k)) ≡ 1 [MOD p ^ k] := by
  simp [Nat.ModEq, geom_sum_peel]

/-- For a prime `p`, `k ≠ 0` and `n ≠ 0`, `p` does not divide the geometric sum of the first `n`
powers of `p ^ k`. -/
private theorem not_dvd_geom_sum {p k n : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hn : n ≠ 0) :
    ¬ p ∣ ∑ i ∈ Finset.range n, p ^ (i * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [(geom_sum_modEq_one p k m).dvd_iff (dvd_pow_self p hk)]
  exact hp.not_dvd_one

/-- Let `p` be prime, `m ≠ 0`, `m ≤ k` and `m ≤ a`. If `p ^ a` is `[k,ℓ]`-deficient-perfect with
divisor `d`, then `d = 1` and `p ^ m ∣ 2`: the divisor-sum equation gives `1 + d ^ k ≡ 0` modulo
`p ^ m`. -/
private theorem eq_one_and_pow_dvd_two_of_klDeficientPerfectWith {p a k l d m : ℕ}
    (hp : p.Prime) (hm : m ≠ 0) (hmk : m ≤ k) (hma : m ≤ a)
    (h : KLDeficientPerfectWith k l (p ^ a) d) : d = 1 ∧ p ^ m ∣ 2 := by
  obtain ⟨hd, -, hsum⟩ := h
  have hk : k ≠ 0 := by omega
  have hpa : p ^ m ∣ p ^ a := pow_dvd_pow p hma
  rw [sigma_prime_pow_eq p a k hp] at hsum
  have hdvd : p ^ m ∣ 1 + d ^ k := by
    rw [← (((geom_sum_modEq_one p k a).of_dvd (pow_dvd_pow p hmk)).add_right (d ^ k)).dvd_iff
      dvd_rfl, hsum]
    exact dvd_add (hpa.trans (dvd_pow_self _ hk)) (hpa.mul_left l)
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  obtain rfl : b = 0 := by
    by_contra hb
    exact hp.not_dvd_one ((Nat.dvd_add_left ((dvd_pow_self p hb).trans (dvd_pow_self _ hk))).mp
      ((dvd_pow_self p hm).trans hdvd))
  exact ⟨pow_zero p, by simpa using hdvd⟩

/-- **Prime powers that are $[1,\ell]$-deficient-perfect with a given divisor.** Let $p$ be a
prime, let $a$, $\ell$ and $d$ be natural numbers, and write $\sigma_1(m)$ for the sum of the
divisors of $m$. Then $d$ is a proper divisor of $p^a$ ($d \mid p^a$ and $d < p^a$) with
$\sigma_1(p^a) + d = p^a + \ell p^a$ if and only if $p = 2$, $\ell = 1$, $d = 1$ and $a \ge 1$.

This is the $k = 1$ part of Theorem 5 of the source.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 5. -/
theorem klDeficientPerfectWith_one_prime_pow_iff
    (p a l d : ℕ) (hp : p.Prime) :
    KLDeficientPerfectWith 1 l (p ^ a) d ↔
      p = 2 ∧ l = 1 ∧ d = 1 ∧ 1 ≤ a := by
  constructor
  · rintro ⟨hdvd, hlt, hsum⟩
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · rw [pow_zero] at hdvd hlt
        exact absurd (Nat.dvd_one.mp hdvd) (Nat.ne_of_lt hlt)
      · exact h
    obtain ⟨rfl, hp2⟩ := eq_one_and_pow_dvd_two_of_klDeficientPerfectWith hp one_ne_zero le_rfl ha
      ⟨hdvd, hlt, hsum⟩
    obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by simpa using hp2)
    simp only [pow_one] at hsum
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ] at hsum
    have hR := sum_range_two_pow_add_one a
    have hcancel : l * 2 ^ a = 1 * 2 ^ a := by omega
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity) hcancel, rfl, ha⟩
  · rintro ⟨rfl, rfl, rfl, ha⟩
    refine ⟨one_dvd _, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
      rw [pow_add, pow_one]
      have hpos : (0 : ℕ) < 2 ^ k := pow_pos (by decide) k
      omega
    · have hR := sum_range_two_pow_add_one a
      simp only [pow_one, one_mul]
      rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ]
      omega

/-- **$[2,\ell]$-deficient-perfect prime powers (corrected).** Let $p$ be a prime and let $a$ and
$\ell$ be natural numbers. If $p^a$ is $[2,\ell]$-deficient-perfect, then $\ell = 1$, and either
$a = 2$, or $p = 2$ and $a = 1$.

The printed statement allows only the exception $a = 2$, $\ell = 1$, and so omits the solution
$p = 2$, $a = 1$, $\ell = 1$, $d = 1$ (the number $2$ of Corollary 1).

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 3. -/
theorem isKLDeficientPerfect_prime_pow_two_imp
    (p a l : ℕ) (hp : p.Prime) :
    IsKLDeficientPerfect 2 l (p ^ a) →
      l = 1 ∧ (a = 2 ∨ (p = 2 ∧ a = 1)) := by
  rintro ⟨d, hd, hlt, hsum⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp_all
  by_cases ha2 : 2 ≤ a
  · have h2 := (eq_one_and_pow_dvd_two_of_klDeficientPerfectWith hp two_ne_zero le_rfl ha2
      ⟨hd, hlt, hsum⟩).2
    have hle := Nat.le_of_dvd two_pos h2
    have h4 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
    omega
  · obtain rfl : a = 1 := by omega
    obtain ⟨rfl, -⟩ := eq_one_and_pow_dvd_two_of_klDeficientPerfectWith hp one_ne_zero
      one_le_two le_rfl ⟨hd, hlt, hsum⟩
    rw [pow_one, ← ArithmeticFunction.sigma_apply, sigma_prime 2 p hp] at hsum
    have hlp : l * p = 2 := by omega
    have hdiv : p ∣ 2 := ⟨l, hlp.symm.trans (Nat.mul_comm l p)⟩
    have hp2 : p = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hp.ne_one
    subst hp2
    have hl1 : l = 1 := by omega
    exact ⟨hl1, Or.inr ⟨rfl, rfl⟩⟩

/-- **$[2,\ell]$-deficient-perfect prime powers, classified.** Let $p$ be a prime and let $a$ and
$\ell$ be natural numbers. Then $p^a$ is $[2,\ell]$-deficient-perfect if and only if $p = 2$,
$a = 1$ and $\ell = 1$.

The printed statement allows the exception $a = 2$, $\ell = 1$ and omits the number $2$. The
exception does not occur, and $2$ is $[2,1]$-deficient-perfect by Corollary 1.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 3 and Corollary 1. -/
theorem isKLDeficientPerfect_prime_pow_two_iff (p a l : ℕ) (hp : p.Prime) :
    IsKLDeficientPerfect 2 l (p ^ a) ↔ p = 2 ∧ a = 1 ∧ l = 1 := by
  constructor
  · intro h
    obtain ⟨rfl, ha⟩ := isKLDeficientPerfect_prime_pow_two_imp p a l hp h
    rcases ha with rfl | ⟨rfl, rfl⟩
    · exfalso
      obtain ⟨d, -, -, hsum⟩ := h
      rw [← ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply_prime_pow hp] at hsum
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
      ring_nf at hsum
      omega
    · exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simpa using isKLDeficientPerfect_two 2

/-- **$[k,\ell]$-near-perfect numbers.** For natural numbers $k$, $\ell$ and $n$, write
$\sigma_k(n) = \sum_{e \mid n} e^k$. The number $n$ is $[k,\ell]$-near-perfect when there is a
divisor $d$ of $n$ with $d < n$ such that $\sigma_k(n) = n^k + d^k + \ell n$. -/
def IsKLNearPerfect (k l n : ℕ) : Prop :=
  ∃ d, KLNearPerfectWith k l n d

/-- **Primes are not $[k,\ell]$-near-perfect.** Let $k$ and $\ell$ be natural numbers with
$\ell \ge 1$ and let $p$ be a prime. Then $p$ is not $[k,\ell]$-near-perfect.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Proposition 2. -/
theorem not_isKLNearPerfect_of_prime (k l p : ℕ)
    (hl : 1 ≤ l) (hp : p.Prime) :
    ¬ IsKLNearPerfect k l p := by
  rintro ⟨d, hd, hlt, hsum⟩
  have hd1 : d = 1 := (Nat.dvd_prime hp).mp hd |>.resolve_right (Nat.ne_of_lt hlt)
  rw [hp.sum_divisors, hd1, one_pow] at hsum
  have hzero : l * p = 0 := Nat.add_left_cancel (hsum.symm.trans (Nat.add_zero _).symm)
  exact (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_le_iff.mp hl) hp.pos)) hzero

private theorem divisor_sum_two_mul_prime_pow (p a : ℕ) (hp : p.Prime) (hpo : Odd p) :
    (∑ e ∈ (2 * p ^ a).divisors, e ^ 1) =
      3 * ∑ i ∈ Finset.range (a + 1), p ^ i := by
  rw [← ArithmeticFunction.sigma_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_two_left.mpr hpo).pow_right a), sigma_prime 1 2 Nat.prime_two,
    ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [Nat.mul_one, pow_one, Nat.reduceAdd]

private theorem sum_three_pow_identity (a : ℕ) :
    2 * (∑ i ∈ Finset.range (a + 1), (3 : ℕ) ^ i) + 1 = 3 * 3 ^ a := by
  simpa [pow_succ, Nat.mul_comm] using geom_sum_mul_add (2 : ℕ) (a + 1)

private theorem nearPerfect_two_mul_prime_pow_eq (p a l d : ℕ)
    (hp : p.Prime) (hpo : Odd p) (hl : 1 ≤ l)
    (h : KLNearPerfectWith 1 l (2 * p ^ a) d) : 2 * p ^ a = 18 := by
  rcases h with ⟨hd, hlt, hsum⟩
  rw [divisor_sum_two_mul_prime_pow p a hp hpo] at hsum
  simp only [pow_one] at hsum
  have ha : a ≠ 0 := by
    intro ha
    subst a
    simp only [pow_zero, mul_one] at hd hlt hsum
    have hd1 : d = 1 :=
      (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_right (Nat.ne_of_lt hlt)
    have hs : 3 = 2 + d + l * 2 := by
      simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one] using hsum
    omega
  have hgeom : (∑ i ∈ Finset.range (a + 1), p ^ i) ≡ 1 [MOD p] := by
    simpa using geom_sum_modEq_one p 1 a
  have hn0 : 2 * p ^ a ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_pow_self p ha) 2)
  have hmod : 3 ≡ d [MOD p] := by
    have hleft := hgeom.mul_left 3
    rw [hsum] at hleft
    have hright : 2 * p ^ a + d + l * (2 * p ^ a) ≡ d [MOD p] := by
      simpa only [zero_add, mul_zero, add_zero] using
        (hn0.add (Nat.ModEq.refl d)).add (hn0.mul_left l)
    exact hleft.symm.trans hright
  have hpd : p ∣ d := by
    by_contra hnd
    have hd2 : d ∣ 2 := (hp.coprime_pow_of_not_dvd hnd).dvd_of_dvd_mul_right hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with rfl | rfl
    · have he : p ∣ 2 := Nat.modEq_zero_iff_dvd.mp
        ((Nat.ModEq.refl 1).add_iff_left.mp (by simpa using hmod))
      exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hpo).symm) he
    · have he : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp
        ((Nat.ModEq.refl 2).add_iff_right.mp (by simpa using hmod))
      exact hp.not_dvd_one he
  have hp3 : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hpd)))
    |>.resolve_left hp.ne_one
  subst p
  have hqpos : 0 < (3 : ℕ) ^ a := pow_pos (by decide) a
  have hidentity : 2 * (∑ i ∈ Finset.range (a + 1), (3 : ℕ) ^ i) + 1 =
      3 * 3 ^ a := sum_three_pow_identity a
  have hl1 : l = 1 := by
    by_contra hne
    have hlarge : 2 * (2 * 3 ^ a) ≤ l * (2 * 3 ^ a) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  subst l
  have hq : 3 ^ a = 2 * d + 3 := by nlinarith
  have hd6 : d ∣ 6 := by
    have htwo : 2 * 3 ^ a = 4 * d + 6 := by omega
    have hdiv : d ∣ 4 * d + 6 := by simpa only [htwo] using hd
    exact (Nat.dvd_add_iff_right (dvd_mul_left d 4)).mpr hdiv
  have hdle : d ≤ 6 := Nat.le_of_dvd (by decide) hd6
  have hale : a ≤ 2 := by
    by_contra hna
    have hpow : (3 : ℕ) ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    omega
  interval_cases a
  · exact (ha rfl).elim
  · have hd0 : d = 0 := by
      simp only [pow_one] at hq
      omega
    subst d
    norm_num at hd
  · rfl

/-- **The only $[1,\ell]$-near-perfect number of the form $2p^a$ is $18$.** For natural numbers
$\ell$ and $n$, say that $n$ is $[1,\ell]$-near-perfect when some divisor $d$ of $n$ with $d < n$
satisfies $\sigma(n) = n + d + \ell n$, where $\sigma(n)$ is the sum of the divisors of $n$. Then
$18$ is $[1,1]$-near-perfect, and for every odd prime $p$ and all natural numbers $a$ and
$\ell \ge 1$, if $2p^a$ is $[1,\ell]$-near-perfect then $2p^a = 18$.

The divisor for $18$ is $d = 3$. This is part 1 of Theorem 14 of the source.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 14. -/
theorem isKLNearPerfect_one_two_mul_prime_pow
    (p a l : ℕ) (hp : p.Prime) (hpo : Odd p) (hl : 1 ≤ l) :
    IsKLNearPerfect 1 1 18 ∧
      (IsKLNearPerfect 1 l (2 * p ^ a) → 2 * p ^ a = 18)
    := by
  refine ⟨?_, ?_⟩
  · refine ⟨3, ?_⟩
    unfold KLNearPerfectWith
    decide
  · rintro ⟨d, hd⟩
    exact nearPerfect_two_mul_prime_pow_eq p a l d hp hpo hl hd

/-- **Twice an odd prime is not $[k,\ell]$-near-perfect.** Let $k$ and $\ell$ be natural numbers
with $\ell \ge 1$ and let $p$ be an odd prime. Then $2p$ is not $[k,\ell]$-near-perfect.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 6. -/
theorem not_isKLNearPerfect_two_mul_prime (k l p : ℕ)
    (hl : 1 ≤ l) (hp : p.Prime) (hpo : Odd p) :
    ¬ IsKLNearPerfect k l (2 * p) := by
  rintro ⟨d, hd, hlt, hsum⟩
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hpo
  have hsigma : (∑ e ∈ (2 * p).divisors, e ^ k) = (1 + 2 ^ k) * (1 + p ^ k) := by
    rw [← ArithmeticFunction.sigma_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_prime k 2 Nat.prime_two, sigma_prime k p hp]
  rw [hsigma] at hsum
  have hprod : (1 + 2 ^ k) * (1 + p ^ k) = 1 + 2 ^ k + p ^ k + (2 * p) ^ k := by
    rw [mul_pow]; ring
  rw [hprod] at hsum
  have hmain : 1 + 2 ^ k + p ^ k = d ^ k + l * (2 * p) := by
    have h2 : (2 * p) ^ k + d ^ k + l * (2 * p)
        = d ^ k + l * (2 * p) + (2 * p) ^ k := by ac_rfl
    rw [h2] at hsum
    exact Nat.add_right_cancel hsum
  have hdiv : d = 1 ∨ d = 2 ∨ d = p := by
    by_cases hpd : p ∣ d
    · obtain ⟨f, rfl⟩ := hpd
      rw [mul_comm 2 p] at hd
      have hd2 : f ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with rfl | rfl
      · exact Or.inr (Or.inr (mul_one p))
      · exfalso
        rw [mul_comm p 2] at hlt
        exact lt_irrefl _ hlt
    · have hcop' : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hd2 : d ∣ 2 := hcop'.dvd_of_dvd_mul_right hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [pow_zero] at hmain
    have hcon : l * (2 * p) = 2 := by omega
    have h := Nat.mul_le_mul_right (2 * p) hl
    rw [one_mul, hcon] at h
    have h2 := hp.two_le
    omega
  · have h2keven : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have heven : Even (l * (2 * p)) := ⟨l * p, by ring⟩
    rcases hdiv with rfl | rfl | hdp
    · simp only [one_pow] at hmain
      have hodd : Odd (p ^ k) := hpo.pow
      have hLHS : Even (1 + 2 ^ k + p ^ k) := (odd_one.add_even h2keven).add_odd hodd
      have hRHS : Odd (1 + l * (2 * p)) := odd_one.add_even heven
      rw [hmain] at hLHS
      exact (Nat.not_odd_iff_even.mpr hLHS) hRHS
    · have h1pk : 1 + p ^ k = l * (2 * p) := by omega
      have hpd1 : p ∣ 1 := by
        have h1 : p ∣ p ^ k := dvd_pow_self p (by omega)
        have h2 : p ∣ l * (2 * p) := ⟨2 * l, by ring⟩
        rw [← h1pk] at h2
        exact (Nat.dvd_add_left h1).mp h2
      exact hp.not_dvd_one hpd1
    · rw [hdp] at hmain
      have h12k : 1 + 2 ^ k = l * (2 * p) := by omega
      have hLHS : Odd (1 + 2 ^ k) := odd_one.add_even h2keven
      rw [h12k] at hLHS
      exact (Nat.not_even_iff_odd.mpr hLHS) heven

/-- **Near $F$-perfect numbers.** A natural number $n$ is near $F$-perfect when it is
$[2,3]$-near-perfect, that is, when some proper divisor $d$ of $n$ ($d \mid n$ and $d < n$)
satisfies $\sigma_2(n) = n^2 + d^2 + 3n$, where $\sigma_2(n) = \sum_{e \mid n} e^2$ is the sum
of the squares of the divisors of $n$. -/
def IsNearFPerfect (n : ℕ) : Prop :=
  IsKLNearPerfect 2 3 n

/-- Let `p` be prime, `k ≥ 1` and `ℓ ≥ 1`. If `p ^ a` is `[k,ℓ]`-near-perfect with divisor `d`,
then `2 ≤ a ≤ k`, `d = 1` and `ℓ = p ^ (k - a) * ∑ i ∈ Finset.range (a - 1), p ^ (i * k)`. -/
private theorem klNearPerfectWith_prime_pow_imp {p a k l d : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hl : 1 ≤ l) (h : KLNearPerfectWith k l (p ^ a) d) :
    2 ≤ a ∧ a ≤ k ∧ d = 1 ∧
      l = p ^ (k - a) * ∑ i ∈ Finset.range (a - 1), p ^ (i * k) := by
  obtain ⟨hdvd, hlt, hsum⟩ := h
  have hk0 : k ≠ 0 := by omega
  rw [sigma_prime_pow_eq p a k hp] at hsum
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hja : j < a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  have hpa : p ∣ p ^ a := dvd_pow_self p (by omega)
  obtain rfl : j = 0 := by
    by_contra hj
    refine not_dvd_geom_sum hp hk0 a.succ_ne_zero (hsum ▸ ?_)
    exact dvd_add (dvd_add (hpa.trans (dvd_pow_self _ hk0))
      ((dvd_pow_self p hj).trans (dvd_pow_self _ hk0))) (hpa.mul_left l)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a from hja)
  rw [Finset.sum_range_succ, geom_sum_peel, ← pow_mul p (b + 1) k, pow_zero, one_pow] at hsum
  have hmain : p ^ k * ∑ i ∈ Finset.range b, p ^ (i * k) = l * p ^ (b + 1) := by omega
  have hb : b ≠ 0 := by
    rintro rfl
    have hpos : 0 < l * p ^ (0 + 1) := Nat.mul_pos hl (pow_pos hp.pos _)
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero] at hmain
    omega
  have hbk : b + 1 ≤ k := by
    by_contra hcon
    refine not_dvd_geom_sum hp hk0 hb (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos k) ?_)
    rw [hmain, ← pow_succ]
    exact (pow_dvd_pow p (by omega)).mul_left l
  refine ⟨by omega, hbk, pow_zero p, Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (b + 1)) ?_⟩
  rw [← hmain, Nat.add_sub_cancel, mul_right_comm, pow_sub_mul_pow p hbk]

private theorem not_isNearFPerfect_prime_pow (p m : ℕ) (hp : p.Prime) :
    ¬ IsNearFPerfect (p ^ m) := by
  rintro ⟨d, h⟩
  obtain ⟨h2, hm, -, hl⟩ := klNearPerfectWith_prime_pow_imp hp one_le_two (by decide) h
  obtain rfl : m = 2 := le_antisymm hm h2
  simp at hl

/-- **No near $F$-perfect number of the form $2^a p^b$ with $b$ even.** For every prime $p$ and
all natural numbers $a$ and $b$ with $b$ even, the number $n = 2^a p^b$ is not near $F$-perfect:
there is no divisor $d$ of $n$ with $d < n$ and $\sigma_2(n) = n^2 + d^2 + 3n$, where
$\sigma_2(n)$ is the sum of the squares of the divisors of $n$.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 15. -/
theorem not_isNearFPerfect_two_pow_mul_prime_pow
    (p a b : ℕ) (hp : p.Prime) (hb : Even b) :
    ¬ IsNearFPerfect (2 ^ a * p ^ b) := by
  rintro ⟨d, hdvd, hlt, hsum⟩
  by_cases ha : a = 0
  · subst ha
    simp only [pow_zero, one_mul] at hdvd hlt hsum
    exact not_isNearFPerfect_prime_pow p b hp ⟨d, hdvd, hlt, hsum⟩
  by_cases hb0 : b = 0
  · subst hb0
    simp only [pow_zero, mul_one] at hdvd hlt hsum
    exact not_isNearFPerfect_prime_pow 2 a Nat.prime_two ⟨d, hdvd, hlt, hsum⟩
  rcases hp.eq_two_or_odd with rfl | hmod
  · rw [← pow_add] at hdvd hlt hsum
    exact not_isNearFPerfect_prime_pow 2 (a + b) Nat.prime_two ⟨d, hdvd, hlt, hsum⟩
  · have hpo : Odd p := Nat.odd_iff.mpr hmod
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
    have hb2 : 2 ≤ b := by
      obtain ⟨r, hr⟩ := hb
      omega
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have hne2 : p ≠ 2 := by
      rintro rfl
      omega
    have hp2le := hp.two_le
    have hp3 : 3 ≤ p := by omega
    have hpp := hp.pos
    set n := 2 ^ (a' + 1) * p ^ (b' + 2) with hn
    have hnpos : 0 < n := by
      rw [hn]
      positivity
    have hn0 : n ≠ 0 := ne_of_gt hnpos
    have h2a : 2 ≤ 2 ^ (a' + 1) := by
      have h := pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by decide) (show 1 ≤ a' + 1 by omega)
      simpa using h
    have hp2_ge : 9 ≤ p ^ 2 := by
      simpa using Nat.pow_le_pow_left hp3 2
    have h1 : p ^ 2 ≤ p ^ (b' + 2) :=
      pow_le_pow_right₀ (show (1 : ℕ) ≤ p by omega) (show 2 ≤ b' + 2 by omega)
    have hpb : 9 ≤ p ^ (b' + 2) := le_trans hp2_ge h1
    have hn18 : 18 ≤ n := by
      rw [hn]
      simpa using Nat.mul_le_mul h2a hpb
    have h2dvd : 2 ∣ n := by
      rw [hn]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have hpdvd : p ∣ n := by
      rw [hn]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
    have hhalf : n / 2 * 2 = n := Nat.div_mul_cancel h2dvd
    have hdivp : n / p * p = n := Nat.div_mul_cancel hpdvd
    have hdvd_half : n / 2 ∣ n := ⟨2, hhalf.symm⟩
    have hdvd_divp : n / p ∣ n := ⟨p, hdivp.symm⟩
    have h1n : 1 < n := by omega
    have hhalf_lt : n / 2 < n := Nat.div_lt_self hnpos (by decide)
    have hdivp_lt : n / p < n := Nat.div_lt_self hnpos (show 1 < p by omega)
    have h1_half : 1 < n / 2 := by omega
    have hn_eq : n = p * (2 ^ (a' + 1) * p ^ (b' + 1)) := by
      rw [hn]
      have hexp : p ^ (b' + 2) = p * p ^ (b' + 1) := by
        rw [show b' + 2 = 1 + (b' + 1) from by omega, pow_add, pow_one]
      rw [hexp]
      ring
    have g2 : 3 ≤ p ^ (b' + 1) := by
      have h := pow_le_pow_right₀ (show (1 : ℕ) ≤ p by omega) (show 1 ≤ b' + 1 by omega)
      rw [pow_one] at h
      omega
    have hM6 : 6 ≤ 2 ^ (a' + 1) * p ^ (b' + 1) := by
      simpa using Nat.mul_le_mul h2a g2
    have hnp_eq : n / p = 2 ^ (a' + 1) * p ^ (b' + 1) := by
      rw [hn_eq]
      exact Nat.mul_div_cancel_left _ hp.pos
    have h1_divp : 1 < n / p := by
      rw [hnp_eq]
      omega
    have hne_half_divp : n / 2 ≠ n / p := by
      intro h
      rw [← h] at hdivp
      have h2eq : (2 : ℕ) = p :=
        Nat.mul_left_cancel (show 0 < n / 2 by omega) (by rw [hhalf, hdivp])
      rw [← h2eq] at hpo
      omega
    have hsub : ({1, n / 2, n / p, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
      · exact Nat.mem_divisors.mpr ⟨hdvd_half, hn0⟩
      · exact Nat.mem_divisors.mpr ⟨hdvd_divp, hn0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
    have g1 : (1 : ℕ) ∉ ({n / 2, n / p, n} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_lt h1_half, ne_of_lt h1_divp, ne_of_lt h1n⟩
    have g2' : n / 2 ∉ ({n / p, n} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_half_divp, ne_of_lt hhalf_lt⟩
    have g3 : n / p ∉ ({n} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      exact ne_of_lt hdivp_lt
    have hle : (∑ e ∈ ({1, n / 2, n / p, n} : Finset ℕ), e ^ 2)
        ≤ ∑ e ∈ n.divisors, e ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => Nat.zero_le _)
    simp only [Finset.sum_insert g1, Finset.sum_insert g2', Finset.sum_insert g3,
      Finset.sum_singleton, one_pow] at hle
    obtain ⟨m, hm⟩ := hdvd
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · rw [zero_mul] at hm
        exact absurd hm hn0
      · exact hpos
    have hm2 : 2 ≤ m := by
      by_contra h
      push Not at h
      have h01 : m = 0 ∨ m = 1 := by omega
      rcases h01 with rfl | rfl
      · rw [mul_zero] at hm
        exact hn0 hm
      · rw [mul_one] at hm
        omega
    have h2d : d * 2 ≤ n := by
      rw [hm]
      exact Nat.mul_le_mul_left d hm2
    have hd_half : d ≤ n / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr h2d
    have hd2sq : d ^ 2 ≤ (n / 2) ^ 2 := Nat.pow_le_pow_left hd_half 2
    have hstep : 1 + (n / p) ^ 2 ≤ 3 * n := by omega
    have hsq : (n / p) ^ 2 * p ^ 2 = n ^ 2 := by
      have e : (n / p) ^ 2 * p ^ 2 = (n / p * p) ^ 2 := by ring
      rw [e, hdivp]
    have hmul : p ^ 2 + n ^ 2 ≤ 3 * n * p ^ 2 := by
      have h := Nat.mul_le_mul_right (p ^ 2) hstep
      have e : (1 + (n / p) ^ 2) * p ^ 2 = p ^ 2 + n ^ 2 := by
        rw [add_mul, one_mul, hsq]
      rw [e] at h
      exact h
    have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hnlt : n < 3 * p ^ 2 := by
      by_contra hcon
      push Not at hcon
      have hle2 : (3 * p ^ 2) * n ≤ n * n := Nat.mul_le_mul_right n hcon
      have e1 : (3 * p ^ 2) * n = 3 * n * p ^ 2 := by ring
      have e2 : n * n = n ^ 2 := by ring
      rw [e1, e2] at hle2
      omega
    have hpb_le : p ^ (b' + 2) ≤ n := by
      rw [hn]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hplt3 : p ^ b' < 3 := by
      have hexp : p ^ (b' + 2) = p ^ b' * p ^ 2 := pow_add p b' 2
      rw [hexp] at hpb_le
      have h2 : p ^ b' * p ^ 2 < 3 * p ^ 2 := lt_of_le_of_lt hpb_le hnlt
      exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
    have hb'_eq : b' = 0 := by
      by_contra h
      have hc1 : 1 ≤ b' := Nat.one_le_iff_ne_zero.mpr h
      have hpow := pow_le_pow_right₀ (show (1 : ℕ) ≤ p by omega) hc1
      rw [pow_one] at hpow
      omega
    subst hb'_eq
    have hn2 : n = 2 ^ (a' + 1) * p ^ 2 := by
      rw [hn]
    have halt3 : 2 ^ (a' + 1) < 3 := by
      rw [hn2] at hnlt
      exact lt_of_mul_lt_mul_right hnlt (Nat.zero_le _)
    have ha'_eq : a' = 0 := by
      by_contra h
      have hc1 : 1 ≤ a' := Nat.one_le_iff_ne_zero.mpr h
      have hpow := pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by decide) (show 2 ≤ a' + 1 by omega)
      norm_num at hpow
      omega
    subst ha'_eq
    have hnfinal : n = 2 * p ^ 2 := by
      rw [hn]
      norm_num
    rw [hnfinal] at hsum
    have hcop : Nat.Coprime 2 (p ^ 2) := (Nat.coprime_two_left.mpr hpo).pow_right 2
    have hsigma : (∑ e ∈ (2 * p ^ 2).divisors, e ^ 2)
        = (1 + 2 ^ 2) * ∑ i ∈ Finset.range (2 + 1), p ^ (i * 2) := by
      rw [← ArithmeticFunction.sigma_apply,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_prime 2 2 Nat.prime_two, ArithmeticFunction.sigma_apply_prime_pow hp]
    have hS : (∑ i ∈ Finset.range (2 + 1), p ^ (i * 2)) = 1 + p ^ 2 + p ^ 4 := by
      rw [show Finset.range (2 + 1) = ({0, 1, 2} : Finset ℕ) from by decide]
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
      norm_num
      ring
    rw [hsigma, hS] at hsum
    have heq : d ^ 2 + p ^ 2 = p ^ 4 + 5 := by
      have e1 : (1 + 2 ^ 2) * (1 + p ^ 2 + p ^ 4) = 5 + 5 * p ^ 2 + 5 * p ^ 4 := by ring
      have e2 : (2 * p ^ 2) ^ 2 = 4 * p ^ 4 := by ring
      rw [e1, e2] at hsum
      omega
    have h5 : 5 < p ^ 2 := by omega
    have hA : d ^ 2 < p ^ 4 := by omega
    have hB : (p ^ 2 - 1) ^ 2 < d ^ 2 := by
      have hexpand : (p ^ 2 - 1) * (p ^ 2 - 1) + 2 * p ^ 2 = p ^ 4 + 1 := by
        have e : p ^ 4 = (p ^ 2) ^ 2 := by ring
        obtain ⟨v, hv⟩ : ∃ v, p ^ 2 = v + 1 := ⟨p ^ 2 - 1, by omega⟩
        rw [e, hv]
        simp only [Nat.add_sub_cancel]
        ring
      rw [sq]
      omega
    have hdu : d < p ^ 2 := by
      by_contra h
      push Not at h
      have hle := Nat.pow_le_pow_left h 2
      have e : (p ^ 2) ^ 2 = p ^ 4 := by ring
      rw [e] at hle
      omega
    have hud : p ^ 2 - 1 < d := by
      by_contra h
      push Not at h
      have hle := Nat.pow_le_pow_left h 2
      omega
    omega

/-- **Near $F_k$-perfect numbers.** For natural numbers $k$ and $n$, the number $n$ is near
$F_k$-perfect when it is $[k,3]$-near-perfect, that is, when some proper divisor $d$ of $n$
($d \mid n$ and $d < n$) satisfies $\sigma_k(n) = n^k + d^k + 3n$, where
$\sigma_k(n) = \sum_{e \mid n} e^k$ is the sum of the $k$-th powers of the divisors of $n$.

No condition $k > 1$ is imposed here; the results that need it assume it. -/
def IsNearFkPerfect (k n : ℕ) : Prop :=
  IsKLNearPerfect k 3 n

private theorem odd_of_dvd_of_odd (e n : ℕ) (hn : Odd n) (he : e ∣ n) : Odd e := by
  obtain ⟨c, rfl⟩ := he
  exact (Nat.odd_mul.mp hn).1

/-- For distinct odd primes `p₁` and `p₂` and exponents `a`, `b` of which at least one is odd,
`σₖ(p₁ ^ a * p₂ ^ b)` is even: every divisor is odd and there are `(a + 1) * (b + 1)` of them. -/
private theorem even_sigma_prime_pow_mul_prime_pow (k : ℕ) {p₁ p₂ a b : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (ho₁ : Odd p₁) (ho₂ : Odd p₂) (hne : p₁ ≠ p₂) (hab : Odd a ∨ Odd b) :
    Even (∑ e ∈ (p₁ ^ a * p₂ ^ b).divisors, e ^ k) := by
  rw [Nat.even_iff, Finset.sum_nat_mod, Finset.sum_congr rfl fun e he => Nat.odd_iff.mp
      (odd_of_dvd_of_odd e _ (ho₁.pow.mul ho₂.pow) (Nat.dvd_of_mem_divisors he)).pow,
    ← Finset.card_eq_sum_ones, ← Nat.even_iff,
    (Nat.coprime_pow_primes a b hp₁ hp₂ hne).card_divisors_mul, Nat.divisors_prime_pow hp₁,
    Nat.divisors_prime_pow hp₂, Finset.card_map, Finset.card_map, Finset.card_range,
    Finset.card_range]
  exact hab.elim (fun h => h.add_one.mul_right _) (fun h => h.add_one.mul_left _)

/-- If `a + b` is odd, or `a` and `b` are both odd, then `a` or `b` is odd. -/
private theorem odd_or_odd_of_parity {a b : ℕ} (h : Odd (a + b) ∨ (Odd a ∧ Odd b)) :
    Odd a ∨ Odd b := by
  simp only [Nat.odd_iff] at h ⊢
  omega

/-- An odd number `n` whose divisor sum `σₖ(n)` is even is not near `F_k`-perfect. -/
private theorem not_isNearFkPerfect_of_odd_of_even_sigma {k n : ℕ} (hn : Odd n)
    (hσ : Even (∑ e ∈ n.divisors, e ^ k)) : ¬ IsNearFkPerfect k n := by
  rintro ⟨d, hd, -, hsum⟩
  rw [hsum] at hσ
  exact Nat.not_even_iff_odd.mpr ((hn.pow.add_odd (odd_of_dvd_of_odd d n hn hd).pow).add_odd
    ((by decide : Odd 3).mul hn)) hσ

/-- **No near $F_k$-perfect number of the form $p_1^a p_2$.** Let $k > 1$, let $p_1$ and $p_2$ be
distinct odd primes and let $a$ be a natural number. Then $p_1^a p_2$ is not near $F_k$-perfect.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 17. -/
theorem not_isNearFkPerfect_prime_pow_mul
    (k p₁ p₂ a : ℕ) (hk : 1 < k) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (ho₁ : Odd p₁) (ho₂ : Odd p₂)
    (hne : p₁ ≠ p₂) :
    ¬ IsNearFkPerfect k (p₁ ^ a * p₂) := by
  have _hk0 : k ≠ 0 := by omega
  rw [← pow_one p₂]
  exact not_isNearFkPerfect_of_odd_of_even_sigma (ho₁.pow.mul ho₂.pow)
    (even_sigma_prime_pow_mul_prime_pow k hp₁ hp₂ ho₁ ho₂ hne (Or.inr odd_one))

/-- **Deficient $F_k$-perfect numbers.** For natural numbers $k$ and $n$, write
$\sigma_k(n) = \sum_{e \mid n} e^k$. The number $n$ is deficient $F_k$-perfect when it is
$[k,3]$-deficient-perfect, that is, when there is a divisor $d$ of $n$ with $d < n$ such that
$\sigma_k(n) + d^k = n^k + 3n$.

This predicate extends the equation to every natural $k$. For $k > 1$ it agrees with
Definition 2 of Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta, and Manjil P. Saikia, "On Near
`F_k`-Perfect and Deficient `F_k`-Perfect Numbers", which uses the name only for $k > 1$; the
results that need $k > 1$ assume it. -/
def IsDeficientFkPerfect (k n : ℕ) : Prop :=
  IsKLDeficientPerfect k 3 n

/-- An odd number `n` whose divisor sum `σₖ(n)` is even is not deficient `F_k`-perfect. -/
private theorem not_isDeficientFkPerfect_of_odd_of_even_sigma {k n : ℕ} (hn : Odd n)
    (hσ : Even (∑ e ∈ n.divisors, e ^ k)) : ¬ IsDeficientFkPerfect k n := by
  rintro ⟨d, hd, -, hsum⟩
  have hodd := hσ.add_odd (odd_of_dvd_of_odd d n hn hd |>.pow (n := k))
  rw [hsum] at hodd
  exact Nat.not_even_iff_odd.mpr hodd (hn.pow.add_odd ((by decide : Odd 3).mul hn))

private theorem odd_prod_of_odd (s : Finset ℕ) (hs : ∀ p ∈ s, Odd p) :
    Odd (∏ p ∈ s, p) :=
  Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one hs

private theorem sigma_prod_eq (k : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ e ∈ (∏ p ∈ s, p).divisors, e ^ k = ∏ p ∈ s, (1 + p ^ k) := by
  rw [← ArithmeticFunction.sigma_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_prod_of_prime s hs]
  exact Finset.prod_congr rfl fun p hp => sigma_prime k p (hs p hp)

private theorem nonempty_of_proper_dvd_prod {s : Finset ℕ} {d : ℕ}
    (hdvd : d ∣ ∏ p ∈ s, p) (hlt : d < ∏ p ∈ s, p) : s.Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hd : d ∈ (1 : ℕ).properDivisors :=
      Nat.mem_properDivisors.mpr (by simpa only [Finset.prod_empty] using And.intro hdvd hlt)
    simp [Nat.properDivisors_one] at hd
  · exact hs

private theorem even_sigma_prod_of_nonempty (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) (hne : s.Nonempty) :
    Even (∑ e ∈ (∏ p ∈ s, p).divisors, e ^ k) := by
  obtain ⟨q, hq⟩ := hne
  rw [sigma_prod_eq k s (fun p hp => (hs p hp).1),
    ← Finset.mul_prod_erase s (fun p => 1 + p ^ k) hq]
  exact ((hs q hq).2.pow.one_add).mul_right _

/-- **No product of distinct odd primes is deficient $F_k$-perfect.** Let $k > 1$ and let $s$ be a
finite set of odd primes. Then $\prod_{p \in s} p$ is not deficient $F_k$-perfect.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 21. -/
theorem not_isDeficientFkPerfect_prod_primes
    (k : ℕ) (hk : 1 < k) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) :
    ¬ IsDeficientFkPerfect k (∏ p ∈ s, p) := by
  intro h
  have _ : k ≠ 0 := by omega
  obtain ⟨d, hdvd, hlt, -⟩ := id h
  exact not_isDeficientFkPerfect_of_odd_of_even_sigma
    (odd_prod_of_odd s fun p hp => (hs p hp).2)
    (even_sigma_prod_of_nonempty k s hs (nonempty_of_proper_dvd_prod hdvd hlt)) h

/-- **No deficient $F_k$-perfect number $p_1^a p_2^b$ with $a + b$ odd or $a, b$ both odd.** Let
$k > 1$ be a natural number, let $p_1 \ne p_2$ be odd primes and let $a, b \ge 1$ be natural
numbers such that $a + b$ is odd or both $a$ and $b$ are odd. Then $n = p_1^a p_2^b$ is not
deficient $F_k$-perfect: there is no divisor $d$ of $n$ with $d < n$ and
$\sigma_k(n) + d^k = n^k + 3n$, where $\sigma_k(n) = \sum_{e \mid n} e^k$.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 19. -/
theorem not_isDeficientFkPerfect_pow_mul_pow
    (k p₁ p₂ a b : ℕ) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (ho₁ : Odd p₁) (ho₂ : Odd p₂)
    (hne : p₁ ≠ p₂)
    (hpar : Odd (a + b) ∨ (Odd a ∧ Odd b)) :
    ¬ IsDeficientFkPerfect k (p₁ ^ a * p₂ ^ b) :=
  not_isDeficientFkPerfect_of_odd_of_even_sigma (ho₁.pow.mul ho₂.pow)
    (even_sigma_prime_pow_mul_prime_pow k hp₁ hp₂ ho₁ ho₂ hne (odd_or_odd_of_parity hpar))

/-- **No prime power is deficient $F$-perfect or near $F$-perfect.** For every prime $p$ and
every natural number $a$, the number $n = p^a$ is neither deficient $F$-perfect nor near
$F$-perfect: there is no divisor $d$ of $n$ with $d < n$ and $\sigma_2(n) + d^2 = n^2 + 3n$, and
no divisor $d$ of $n$ with $d < n$ and $\sigma_2(n) = n^2 + d^2 + 3n$, where $\sigma_2(n)$ is the
sum of the squares of the divisors of $n$.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 1. -/
theorem prime_pow_not_fPerfect (p a : ℕ)
    (hp : p.Prime) :
    ¬ IsDeficientFPerfect (p ^ a) ∧ ¬ IsNearFPerfect (p ^ a) :=
  ⟨fun h => absurd (isKLDeficientPerfect_prime_pow_two_imp p a 3 hp h).1 (by decide),
    not_isNearFPerfect_prime_pow p a hp⟩

/-- **No deficient $F_k$-perfect number $p_1^a p_2$ with distinct odd primes.** Let $k > 1$ be
a natural number, let $p_1 \ne p_2$ be odd primes and let $a$ be a natural number. Then
$p_1^a p_2$ is not deficient $F_k$-perfect.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 16. -/
theorem not_isDeficientFkPerfect_prime_pow_mul
    (k p₁ p₂ a : ℕ) (hk : 1 < k) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (ho₁ : Odd p₁) (ho₂ : Odd p₂)
    (hne : p₁ ≠ p₂) :
    ¬ IsDeficientFkPerfect k (p₁ ^ a * p₂) := by
  have _ : k ≠ 0 := by omega
  rw [← pow_one p₂]
  exact not_isDeficientFkPerfect_of_odd_of_even_sigma (ho₁.pow.mul ho₂.pow)
    (even_sigma_prime_pow_mul_prime_pow k hp₁ hp₂ ho₁ ho₂ hne (Or.inr odd_one))

/-- **Prime powers that are $[k,\ell]$-near-perfect.** Let $p$ be a prime, let $a$, $k$, $\ell$
and $d$ be natural numbers with $k \ge 1$ and $\ell \ge 1$, and write
$\sigma_k(m) = \sum_{e \mid m} e^k$. Then $d$ is a proper divisor of $p^a$ ($d \mid p^a$ and
$d < p^a$) with $\sigma_k(p^a) = (p^a)^k + d^k + \ell p^a$ if and only if $2 \le a \le k$,
$d = 1$ and $\ell = p^{k-a} \sum_{i=0}^{a-2} p^{ik}$.

The source prints the conclusion $a = k$, which is false: for $p = 2$, $a = 2$, $k = 3$,
$\ell = 2$, $d = 1$ one has $\sigma_3(4) = 73 = 4^3 + 1^3 + 2 \cdot 4$ with $a \ne k$. The
printed form is the case $a = k$ of the identity $\sum_{i=1}^{a-1} p^{ik} = \ell p^a$.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 4. -/
theorem klNearPerfectWith_prime_pow_iff
    (p a k l d : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    KLNearPerfectWith k l (p ^ a) d ↔
      2 ≤ a ∧ a ≤ k ∧ d = 1 ∧
        l = p ^ (k - a) *
          ∑ i ∈ Finset.range (a - 1), p ^ (i * k) := by
  constructor
  · exact klNearPerfectWith_prime_pow_imp hp hk hl
  · rintro ⟨ha2, hak, rfl, rfl⟩
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans ha2)
    refine ⟨one_dvd _, ?_, ?_⟩
    · calc (1 : ℕ) < p := hp.one_lt
        _ ≤ p ^ (a' + 1) := Nat.le_self_pow (by omega) p
    · rw [sigma_prime_pow_eq p (a' + 1) k hp, Finset.sum_range_succ, geom_sum_peel,
        Nat.add_sub_cancel, one_pow, mul_right_comm, pow_sub_mul_pow p hak, ← pow_mul]
      omega

/-- **No near $F_k$-perfect number $p_1^a p_2^b$ with $a + b$ odd or $a, b$ both odd.** Let
$k > 1$, let $p_1 \ne p_2$ be odd primes and let $a, b \ge 1$ be natural numbers such that
$a + b$ is odd or both $a$ and $b$ are odd. Then $p_1^a p_2^b$ is not near $F_k$-perfect.

Source: Flora Jeba S, Anirban Roy, Pankaj Jyoti Mahanta,
and Manjil P. Saikia, "On Near `F_k`-Perfect and Deficient
`F_k`-Perfect Numbers", Theorem 20. -/
theorem not_isNearFkPerfect_pow_mul_pow
    (k p₁ p₂ a b : ℕ) (hk : 1 < k) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (ho₁ : Odd p₁) (ho₂ : Odd p₂)
    (hne : p₁ ≠ p₂) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpar : Odd (a + b) ∨ (Odd a ∧ Odd b)) :
    ¬ IsNearFkPerfect k (p₁ ^ a * p₂ ^ b) := by
  -- The parity argument does not use `hk`, `ha` or `hb`; this keeps them referenced.
  have _nontrivial : k ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 := by omega
  exact not_isNearFkPerfect_of_odd_of_even_sigma (ho₁.pow.mul ho₂.pow)
    (even_sigma_prime_pow_mul_prime_pow k hp₁ hp₂ ho₁ ho₂ hne (odd_or_odd_of_parity hpar))

end MathlibExt.NumberTheory.FkPerfectWanted
