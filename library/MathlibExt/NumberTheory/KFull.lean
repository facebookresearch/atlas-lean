/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/367.lean` (Formal Conjectures, revision
052e41081fc7cd924311c33dbde51b56b2d6dd40), for the threshold in `Erdos367.B`:
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic

/-!
# `k`-full numbers

Following Li–Wang–Wang–Yi ("Some ergodic theorems over squarefree numbers and
squarefull numbers", Acta Arith. 221 (2025), no. 2, 117-140): for an integer
`k ≥ 2`, a natural number `n` is `k`-full if `p ^ k ∣ n` for every prime factor
`p` of `n`.

The source works with positive naturals: `0` is excluded and `1` is `k`-full
vacuously (it has no prime factors). `Nat.IsKFull` below is total in `k`, so its
values at `k = 0` and `k = 1` are documented and proved explicitly
(`Nat.isKFull_k_eq_zero`, `Nat.isKFull_k_eq_one`); source-facing consequences
(such as `Nat.isKFull_of_two_le`) assume `2 ≤ k`. The `k = 2` specialization
(`Nat.isKFull_two`) is the squarefull/powerful case.

The function `Nat.kFullPart` keeps the full exponent of each prime whose multiplicity
is at least `k`. Its specialization at `k = 2` is `Nat.powerfulPart`.
-/

namespace Nat

@[expose]
public section

/-- **$k$-full numbers.** Let $k$ be a natural number. A natural number $n$ is $k$-full if
$n \ne 0$ and $p^k$ divides $n$ for every prime $p$ dividing $n$.

The definition makes sense for every $k$; the source considers only $k \ge 2$. -/
public def IsKFull (k n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ k ∣ n

/-- **The $k$-full part of a natural number.** For $n > 0$ take the product of $p^{v_p(n)}$
over prime divisors $p$ of $n$ with $v_p(n) \ge k$. This gives $n$ for $k = 0, 1$.
At $n = 0$ the product is empty and gives $1$ for every $k$.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/367.lean` (`Erdos367.B`, revision
`052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
public def kFullPart (k n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with k ≤ n.factorization p, p ^ n.factorization p

/-- The $k$-full part is positive for all naturals $k,n$, including $n = 0$. -/
public theorem kFullPart_pos (k n : ℕ) : 0 < kFullPart k n :=
  Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun _ h =>
    pow_ne_zero _ (prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).ne_zero

/-- **Prime exponents of the $k$-full part.** For all natural numbers $k,n,p$, the exponent
of $p$ in the $k$-full part of $n$ is the whole exponent in $n$ if it is at least $k$, and
zero otherwise. -/
public theorem kFullPart_factorization (k n p : ℕ) :
    (kFullPart k n).factorization p =
      if k ≤ n.factorization p then n.factorization p else 0 := by
  let f := n.factorization.filter (fun q => k ≤ n.factorization q)
  have le : f ≤ n.factorization := by
    intro i
    simp [f, Finsupp.filter_apply]
    split <;> omega
  have eq : kFullPart k n = f.prod (· ^ ·) := by
    unfold kFullPart Finsupp.prod f
    rw [Finsupp.support_filter, support_factorization]
    exact Finset.prod_congr rfl fun i hi => by
      rw [Finsupp.filter_apply, ite_eq_left (Finset.mem_filter.mp hi).2]
  rw [eq, factorization_prod_pow_eq_self_of_le_factorization le]
  exact Finsupp.filter_apply _ _ _

/-- **Powerful part of a natural number.** For a natural number $n \ge 1$ and a prime $p$, let
$v_p(n)$ be the exponent of $p$ in $n$. The powerful (or $2$-full) part of $n$ is the product of
the prime powers $p^{v_p(n)}$ over the primes $p$ dividing $n$ with $v_p(n) \ge 2$ (and $1$ if
there are none). The powerful part of $0$ is defined to be $1$. -/
public def powerfulPart (n : ℕ) : ℕ :=
  kFullPart 2 n

/-- At threshold two, the $k$-full part is the powerful part for every natural $n$. -/
@[simp] public theorem kFullPart_two (n : ℕ) : kFullPart 2 n = powerfulPart n := rfl

/-- The powerful part is positive for every natural $n$, including $0$. -/
public theorem powerfulPart_pos (n : ℕ) : 0 < powerfulPart n := kFullPart_pos 2 n

@[simp] public theorem powerfulPart_zero : powerfulPart 0 = 1 := by
  simp [powerfulPart, kFullPart]

@[simp] public theorem powerfulPart_one : powerfulPart 1 = 1 := by
  simp [powerfulPart, kFullPart]

/-- **Prime exponents of the powerful part.** For natural numbers $n$ and $p$, write $v_p(n)$ for
the exponent of $p$ in the prime factorization of $n$ (it is $0$ when $p$ is not a prime factor
of $n$). Then the exponent of $p$ in the powerful part of $n$ equals $v_p(n)$ if $v_p(n) \ge 2$,
and $0$ otherwise. -/
public theorem powerfulPart_factorization (n p : ℕ) :
    (powerfulPart n).factorization p =
      if 2 ≤ n.factorization p then n.factorization p else 0 :=
  kFullPart_factorization 2 n p

/-- **The powerful part of $n$ divides $n$.** For every natural number $n$, the powerful part
of $n$ divides $n$. -/
public theorem powerfulPart_dvd (n : ℕ) : powerfulPart n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [powerfulPart_zero]
    exact one_dvd 0
  · rw [← Nat.factorization_le_iff_dvd (powerfulPart_pos n).ne' hn]
    intro q
    rw [powerfulPart_factorization]
    split_ifs with h
    · exact le_rfl
    · exact zero_le _

/-- **Factorization criterion for $k$-full numbers.** Let $k$ and $n$ be natural numbers with
$n \ne 0$, and write $v_p(n)$ for the exponent of a prime $p$ in the prime factorization of
$n$. Then $n$ is $k$-full if and only if $k \le v_p(n)$ for every prime $p$ dividing $n$. -/
public theorem isKFull_iff_factorization {k n : ℕ} (hn : n ≠ 0) :
    IsKFull k n ↔ ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p := by
  constructor
  · intro h p hp hpn
    exact (hp.pow_dvd_iff_le_factorization hn).mp (h.2 p hp hpn)
  · intro h
    exact ⟨hn, fun p hp hpn => (hp.pow_dvd_iff_le_factorization hn).mpr (h p hp hpn)⟩

/-- **Zero is not $k$-full.** For every natural number $k$, the number $0$ is not $k$-full.

The source works with positive integers. -/
public theorem not_isKFull_zero (k : ℕ) : ¬ IsKFull k 0 := fun h => h.1 rfl

/-- **One is $k$-full.** For every natural number $k$, the number $1$ is $k$-full: it is nonzero
and has no prime divisors. -/
public theorem isKFull_one (k : ℕ) : IsKFull k 1 :=
  ⟨one_ne_zero, fun _p hp hpn => absurd (Nat.dvd_one.mp hpn) hp.ne_one⟩

/-- **The $0$-full numbers.** A natural number $n$ is $0$-full if and only if $n \ne 0$, since
$p^0 = 1$ divides $n$ for every prime $p$.

The source considers only $k$-full numbers with $k \ge 2$. -/
public theorem isKFull_k_eq_zero {n : ℕ} : IsKFull 0 n ↔ n ≠ 0 := by
  constructor
  · exact fun h => h.1
  · intro hn
    refine ⟨hn, fun p _ _ => ?_⟩
    rw [pow_zero]
    exact one_dvd n

/-- **The $1$-full numbers.** A natural number $n$ is $1$-full if and only if $n \ne 0$, since
$p^1 = p$ divides $n$ for every prime $p$ dividing $n$.

The source considers only $k$-full numbers with $k \ge 2$. -/
public theorem isKFull_k_eq_one {n : ℕ} : IsKFull 1 n ↔ n ≠ 0 := by
  constructor
  · exact fun h => h.1
  · intro hn
    exact ⟨hn, fun _ _ hpn => by simpa using hpn⟩

/-- **Monotonicity of $k$-fullness in $k$.** Let $j \le k$ be natural numbers. Every $k$-full
natural number is $j$-full. -/
public theorem isKFull_mono {j k n : ℕ} (hjk : j ≤ k) (h : IsKFull k n) :
    IsKFull j n :=
  ⟨h.1, fun p hp hpn => (pow_dvd_pow p hjk).trans (h.2 p hp hpn)⟩

/-- **For $k \ge 2$, $k$-full numbers are $2$-full.** Let $k \ge 2$ be a natural number. Every
$k$-full natural number is $2$-full. -/
public theorem isKFull_of_two_le {k n : ℕ} (hk : 2 ≤ k) (h : IsKFull k n) :
    IsKFull 2 n :=
  isKFull_mono hk h

/-- **The $2$-full numbers.** A natural number $n$ is $2$-full if and only if $n \ne 0$ and $p^2$
divides $n$ for every prime $p$ dividing $n$. These are the squarefull (also called powerful)
numbers. -/
public theorem isKFull_two {n : ℕ} :
    IsKFull 2 n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n :=
  Iff.rfl

/-- **Multiplying a $k$-full number by a large prime power.** Let $p$ be a prime and let $k \le e$
be natural numbers. If $m$ is $k$-full, then so is $p^e m$. -/
public theorem isKFull_prime_pow_mul {k e m p : ℕ} (hp : p.Prime) (hke : k ≤ e)
    (hm : IsKFull k m) : IsKFull k (p ^ e * m) := by
  refine ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm.1, fun q hq hd => ?_⟩
  rcases eq_or_ne q p with rfl | hne
  · exact (pow_dvd_pow q hke).trans (dvd_mul_right ..)
  · have hqm : q ∣ m := (hq.dvd_mul.mp hd).resolve_left fun h => hne
      (Nat.prime_dvd_prime_iff_eq hq hp |>.mp (hq.dvd_of_dvd_pow h))
    exact (hm.2 q hq hqm).trans (dvd_mul_left ..)

/-- **Removing a prime from a $k$-full number.** Let $p$ be a prime. If $n$ is $k$-full, then so
is the part of $n$ coprime to $p$, that is, $n$ divided by the largest power of $p$ dividing it. -/
public theorem isKFull_ordCompl {k n p : ℕ} (hp : p.Prime) (hn : IsKFull k n) :
    IsKFull k (ordCompl[p] n) := by
  apply (isKFull_iff_factorization (Nat.ordCompl_pos p hn.1).ne').mpr
  intro q hq hd
  have hne : q ≠ p := fun h => Nat.not_dvd_ordCompl hp hn.1 (h ▸ hd)
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hne]
  exact (isKFull_iff_factorization hn.1).mp hn q hq (hd.trans (Nat.ordCompl_dvd n p))

end
end Nat
