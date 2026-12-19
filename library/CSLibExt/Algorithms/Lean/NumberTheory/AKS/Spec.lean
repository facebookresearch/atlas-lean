/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The AKS primality test

The deterministic primality test of Agrawal, Kayal and Saxena as a Boolean function of `n`.
Write $L = \operatorname{size}(n)$ for the number of binary digits of $n$, so that
$2^{L-1} \le n < 2^L$ for $n \ge 1$. On input $n$ the test

1. rejects $n < 2$;
2. rejects $n$ if it is a perfect power $a^b$ with $b \ge 2$;
3. finds the least $r \ge 2$ such that $n^k \not\equiv 1 \pmod r$ for $1 \le k \le L^2$
   (`aksR`, searching at most up to $L^5 + 3$);
4. rejects $n$ if some $a$ with $2 \le a \le \min(r, n - 1)$ has $\gcd(a, n) > 1$;
5. accepts $n$ if $n \le r$;
6. accepts $n$ exactly when $(X + a)^n \equiv X^n + a$ in $(\mathbb{Z}/n\mathbb{Z})[X]/(X^r - 1)$
   for every $a$ with $1 \le a \le \lfloor \sqrt{r L^2} \rfloor + 1$.

This form of the test is derived here from the algorithm of the paper (p. 784). It uses
$L \ge \log_2 n$ in place of $\log_2 n$, and the least $r$ for which every power $n^k$ with
$k \le L^2$ avoids $1$ modulo $r$: such an $r$ either shares a factor with $n$, which step 4
detects, or has $\operatorname{ord}_r(n) > L^2$. It checks
$\lfloor \sqrt{r L^2} \rfloor + 1$ congruences in place of the paper's
$\lfloor \sqrt{\varphi(r)} \log_2 n \rfloor$.

## References

* [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P* (the algorithm, p. 784)][agrawal2004primes]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

/-- **Perfect powers.** A natural number $n$ is a perfect power when $n = a^b$ for some natural
numbers $a$ and $b \ge 2$. In particular $0 = 0^2$ and $1 = 1^2$ are perfect powers.

Source: [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P* (step 1 of the algorithm,
p. 784)][agrawal2004primes]. -/
def IsPerfectPower (n : ℕ) : Prop := ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = n

/-- **AKS moduli.** Let $n$ be a natural number with $s$ binary digits. A natural number $r$ is an
AKS modulus for $n$ when $n^k \bmod r \ne 1$ for every $k$ with $1 \le k \le s^2$. For $r \ge 2$
coprime to $n$ this says that the multiplicative order of $n$ modulo $r$ exceeds $s^2$, and every
divisor $r \ge 2$ of $n$ is an AKS modulus for $n$.

Source: derived here, adapting step 2 of the algorithm of [M. Agrawal, N. Kayal and N. Saxena,
*PRIMES is in P* (p. 784)][agrawal2004primes], which asks for the order of $n$ modulo $r$ to exceed
$\log_2^2 n$, with $s$ in place of $\log_2 n$. -/
def IsGoodModulus (n r : ℕ) : Prop := ∀ k ∈ Finset.Icc 1 (Nat.size n ^ 2), n ^ k % r ≠ 1

instance (n r : ℕ) : Decidable (IsGoodModulus n r) := by
  unfold IsGoodModulus; infer_instance

/- **Bounded search for an AKS modulus.** Starting from `r`, return the first AKS modulus for
`n` among `r, r + 1, …, r + fuel - 1`, or `r + fuel` if there is none. -/
def aksRAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => if IsGoodModulus n r then r else aksRAux n fuel (r + 1)

/-- **The AKS modulus.** Let $n$ be a natural number with $s$ binary digits. The AKS modulus of $n$
is the least $r$ with $2 \le r \le s^5 + 3$ such that $n^k \bmod r \ne 1$ for every $k$ with
$1 \le k \le s^2$, and $s^5 + 4$ if there is no such $r$ (which does not happen for $n \ge 2$).

Source: derived here, adapting step 2 of the algorithm of [M. Agrawal, N. Kayal and N. Saxena,
*PRIMES is in P* (p. 784)][agrawal2004primes], with $s$ in place of $\log_2 n$ and a search bounded
by $s^5 + 3$. -/
def aksR (n : ℕ) : ℕ := aksRAux n (Nat.size n ^ 5 + 2) 2

/-- **The number of AKS congruences.** For natural numbers $n$ and $r$, where $n$ has $s$ binary
digits, the AKS congruence bound is $\lfloor \sqrt{r s^2} \rfloor + 1$.

Source: derived here, in place of the bound $\lfloor \sqrt{\varphi(r)} \log_2 n \rfloor$ of step 5
of the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*
(p. 784)][agrawal2004primes]. -/
def congBound (n r : ℕ) : ℕ := Nat.sqrt (r * Nat.size n ^ 2) + 1

/-- **The AKS congruence.** For natural numbers $n$, $r$ and $a$, the AKS congruence holds when
$(X + a)^n$ and $X^n + a$ have the same remainder modulo $X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$.
For $r \ge 1$ the polynomial $X^r - 1$ is monic and this is the congruence
$(X + a)^n \equiv X^n + a \pmod{X^r - 1, n}$. For $r = 0$ and $n \ge 2$ the divisor $X^0 - 1 = 0$ is
not monic, the remainder leaves both sides unchanged, and the condition is $(X + a)^n = X^n + a$ in
$(\mathbb{Z}/n\mathbb{Z})[X]$.

Source: [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P* (step 5 of the algorithm,
p. 784)][agrawal2004primes]. -/
def CongHolds (n r a : ℕ) : Prop :=
  ((X + C (a : ZMod n)) ^ n) %ₘ (X ^ r - 1) = (X ^ n + C (a : ZMod n)) %ₘ (X ^ r - 1)

/-- **Small common factors.** For natural numbers $n$ and $r$, $n$ has a small common factor up to
$r$ when some $a$ with $2 \le a \le \min(r, n - 1)$ has $\gcd(a, n) > 1$.

Source: derived here, adapting step 3 of the algorithm of [M. Agrawal, N. Kayal and N. Saxena,
*PRIMES is in P* (p. 784)][agrawal2004primes], which asks for $1 < \gcd(a, n) < n$ for some
$a \le r$. -/
def HasSmallFactor (n r : ℕ) : Prop := ∃ a ∈ Finset.Icc 2 (min r (n - 1)), 1 < Nat.gcd a n

open Classical in
/-- **The AKS primality test.** Let $n$ be a natural number with $s$ binary digits, and let $r$ be
the least $r$ with $2 \le r \le s^5 + 3$ such that $n^k \bmod r \ne 1$ for every $k$ with
$1 \le k \le s^2$ (or $s^5 + 4$ if there is none). The AKS test accepts $n$ exactly when $n \ge 2$;
$n$ is not of the form $a^b$ with $b \ge 2$; no $a$ with $2 \le a \le \min(r, n - 1)$ has
$\gcd(a, n) > 1$; and either $n \le r$, or $(X + a)^n$ and $X^n + a$ have the same remainder modulo
$X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$ for every $a$ with
$1 \le a \le \lfloor \sqrt{r s^2} \rfloor + 1$.

Source: derived here, adapting the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in
P* (p. 784)][agrawal2004primes]: $s$ replaces $\log_2 n$, $\lfloor \sqrt{r s^2} \rfloor + 1$
congruences replace $\lfloor \sqrt{\varphi(r)} \log_2 n \rfloor$, the gcd step stops at
$\min(r, n - 1)$, and the search for $r$ stops at $s^5 + 3$. -/
noncomputable def aksTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && !decide (IsPerfectPower n) && !decide (HasSmallFactor n (aksR n)) &&
    (decide (n ≤ aksR n) ||
      decide (∀ a ∈ Finset.Icc 1 (congBound n (aksR n)), CongHolds n (aksR n) a))

end Cslib.Algorithms.Lean.AKS
