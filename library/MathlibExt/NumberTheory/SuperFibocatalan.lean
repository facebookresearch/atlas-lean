/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.NumberTheory.GeneralizedFibocatalanNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Fibonacci and Lucas polynomial identities for super FiboCatalan numbers

This module proves the Fibonacci and Lucas cross-product identities and uses them to relate
consecutive FiboCatalan numbers and consecutive Lucas Catalan numbers. It also proves the
integrality of a fibonomial quotient and of the super FiboCatalan numbers.
-/

public section

namespace MathlibExt.NumberTheory.SuperFibocatalanWanted

/-- For a sequence `u` with `u 0 = 0`, `u 1 = 1` and `u (k + 2) = s * u (k + 1) + t * u k`,
shifting both pairs of indices by one multiplies the cross product by `-t`:
`u (n + k) * u (k + 1) - u (n + k + 1) * u k = (-t) ^ k * u n`. -/
private theorem mul_sub_mul_shift_of_rec {R : Type*} [CommRing R] (s t : R) (u : ℕ → R)
    (h0 : u 0 = 0) (h1 : u 1 = 1) (hrec : ∀ k, u (k + 2) = s * u (k + 1) + t * u k) (n k : ℕ) :
    u (n + k) * u (k + 1) - u (n + k + 1) * u k = (-t) ^ k * u n := by
  induction k with
  | zero => simp [h0, h1]
  | succ k ih =>
    rw [Nat.add_succ n k, pow_succ, hrec k, hrec (n + k)]
    linear_combination -t * ih

/-- **Fibonacci identity $F_{2n} F_{n+2} - F_{2n+2} F_n = (-1)^n F_n$.** For every natural
number $n$, the Fibonacci numbers ($F_0 = 0$, $F_1 = 1$, $F_{k+2} = F_{k+1} + F_k$) satisfy
$F_{2n} F_{n+2} - F_{2n+2} F_n = (-1)^n F_n$.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Lemma 6. -/
theorem fib_mul_sub_mul (n : ℕ) :
    (Nat.fib (2 * n) : ℤ) * (Nat.fib (n + 2) : ℤ) -
        (Nat.fib (2 * n + 2) : ℤ) * (Nat.fib n : ℤ) =
      (-1) ^ n * (Nat.fib n : ℤ) := by
  have shift := mul_sub_mul_shift_of_rec 1 1 (fun k => (Nat.fib k : ℤ)) (by simp) (by simp)
    (fun k => by simp [Nat.fib_add_two, add_comm]) n n
  rw [two_mul, Nat.fib_add_two (n := n), Nat.fib_add_two (n := n + n)]
  push_cast
  linear_combination shift

open MetaMathlibExt

/-- A carry from adding the two remainders forces a carry when at least one is doubled. -/
private theorem superFibonacciCatalan_floor_le (m n d : ℕ) (hd : 0 < d) :
    m / d + n / d + (m + n) / d ≤ (2 * m) / d + (2 * n) / d := by
  rw [two_mul m, two_mul n, Nat.add_div (a := m) (b := n) hd,
    Nat.add_div (a := m) (b := m) hd, Nat.add_div (a := n) (b := n) hd]
  split_ifs <;> omega

/-- **Super FiboCatalan numbers are positive integers.** For all natural numbers $m$ and $n$, the
super FiboCatalan number

$$S(m, n)_F = \frac{F_{2m}!\, F_{2n}!}{F_m!\, F_n!\, F_{m+n}!},$$

where $F_j!$ denotes the Fibonacci factorial, is a positive integer: it equals $k$ for some
natural number $k \ge 1$.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Corollary 5. -/
theorem superFibonacciCatalan_isPosInt (m n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (k : ℚ) =
      fibonacciFactorial (2 * m) * fibonacciFactorial (2 * n) /
        (fibonacciFactorial m * fibonacciFactorial n *
          fibonacciFactorial (m + n)) :=
  fibonacciFactorial_ratio_isPosInt_of_floor_le m n (m + n) (2 * m) (2 * n)
    (superFibonacciCatalan_floor_le m n)

/-- **FiboCatalan numbers.** For a natural number $n$, the FiboCatalan number is the rational
number $C_{n,F} = F_{2n}!/(F_n! \, F_{n+1}!)$, where $F_j$ is the $j$-th Fibonacci number and
$F_k! = F_1 F_2 \cdots F_k$ is the Fibonacci factorial. -/
@[expose] noncomputable def fiboCatalan (n : ℕ) : ℚ :=
  fibonacciFactorial (2 * n) /
    (fibonacciFactorial n * fibonacciFactorial (n + 1))

/-- **An identity between consecutive FiboCatalan numbers.** Let $F_k$ be the Fibonacci
numbers, $F_k! = F_1 F_2 \cdots F_k$ the Fibonacci factorial and
$C_{k,F} = F_{2k}!/(F_k! \, F_{k+1}!)$ the FiboCatalan number. For every natural number $n$,
in $\mathbb{Q}$,
$$F_{2n+1} F_{2n} C_{n,F} - F_{n+1} F_n C_{n+1,F}
= (-1)^n F_n F_{2n+1} \frac{F_{2n}!}{F_{n+2}! \, F_n!}.$$

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Theorem 7. -/
theorem fiboCatalan_identity (n : ℕ) :
    (Nat.fib (2 * n + 1) : ℚ) * (Nat.fib (2 * n) : ℚ) *
          fiboCatalan n -
        (Nat.fib (n + 1) : ℚ) * (Nat.fib n : ℚ) *
          fiboCatalan (n + 1) =
      (-1) ^ n * (Nat.fib n : ℚ) * (Nat.fib (2 * n + 1) : ℚ) *
        (fibonacciFactorial (2 * n) /
          (fibonacciFactorial (n + 2) * fibonacciFactorial n)) := by
  have h : (Nat.fib (2 * n) : ℚ) * Nat.fib (n + 2) -
      (Nat.fib (2 * n + 2) : ℚ) * Nat.fib n = (-1) ^ n * (Nat.fib n : ℚ) := by
    exact_mod_cast fib_mul_sub_mul n
  rw [← h]
  simp only [fiboCatalan, Nat.mul_add, Nat.mul_one]
  field_simp [fibonacciFactorial_ne]
  simp only [fibonacciFactorial]
  ring

/-- **Fibonomial coefficients.** For natural numbers $n$ and $k$, the fibonomial coefficient
$\binom{n}{k}_F$ is the rational number $F_n!/(F_k! \, F_{n-k}!)$ when $k \le n$, where $F_i$ is
the $i$-th Fibonacci number and $F_j! = F_1 F_2 \cdots F_j$ is the Fibonacci factorial, and $0$
when $k > n$. -/
@[expose] noncomputable def fibonomial (n k : ℕ) : ℚ :=
  if k ≤ n then
    fibonacciFactorial n /
      (fibonacciFactorial k * fibonacciFactorial (n - k))
  else 0

/-- **Integrality of $F_{2n+1} F_{2n}!/(F_{n+2}! \, F_n!)$.** Let $F_k$ be the Fibonacci
numbers, $F_k! = F_1 F_2 \cdots F_k$ the Fibonacci factorial and, for $k \le m$,
$\binom{m}{k}_F = F_m!/(F_k! \, F_{m-k}!)$ the fibonomial coefficient. For every natural
number $n \ge 1$,
$$F_{2n+1} \frac{F_{2n}!}{F_{n+2}! \, F_n!} = \frac{1}{F_{n+2}} \binom{2n+1}{n}_F,$$
and this rational number is an integer.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Corollary 8. -/
theorem fib_mul_factorialQuotient_eq_and_isInt
    (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (2 * n + 1) : ℚ) *
          (fibonacciFactorial (2 * n) /
            (fibonacciFactorial (n + 2) * fibonacciFactorial n)) =
        fibonomial (2 * n + 1) n / (Nat.fib (n + 2) : ℚ) ∧
      ∃ k : ℤ, (k : ℚ) =
        (Nat.fib (2 * n + 1) : ℚ) *
          (fibonacciFactorial (2 * n) /
            (fibonacciFactorial (n + 2) * fibonacciFactorial n)) := by
  constructor
  · rw [fibonomial, ite_eq_left (by omega), show 2 * n + 1 - n = n + 1 by omega]
    simp only [fibonacciFactorial, div_eq_mul_inv, mul_inv_rev]
    ring
  · -- With parameters (n, 1), the generalized FiboCatalan number is exactly this quotient.
    obtain ⟨k, _, hk⟩ := generalizedFibonacciCatalan_isPosInt n 1
    refine ⟨k, ?_⟩
    rw [Int.cast_natCast, hk, generalizedFibonacciCatalan, fibonacciJordanQuotient]
    rw [show 1 + n + 1 = n + 2 by omega, fibonacciFactorial_one, fibonacciFactorial_two,
      mul_one, one_mul]
    simp only [fibonacciFactorial, div_eq_mul_inv, mul_inv_rev]
    ring

/-- **Lucas polynomials in $s$ and $t$.** The Lucas polynomials $\{n\}$, for natural numbers
$n$, are the polynomials in two variables $s$ and $t$ with integer coefficients defined by
$\{0\} = 0$, $\{1\} = 1$ and $\{n + 2\} = s\{n + 1\} + t\{n\}$ for every $n \ge 0$. -/
@[expose] noncomputable def lucasPoly : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => MvPolynomial.X 0 * lucasPoly (n + 1) +
      MvPolynomial.X 1 * lucasPoly n

open MvPolynomial in
/-- **Cross-product identity for Lucas polynomials.** For every natural number $n$, the Lucas
polynomials $\{k\}$ in $s$ and $t$ satisfy
$\{2n\}\{n + 2\} - \{2n + 2\}\{n\} = (-1)^n \{2\} t^n \{n\}$.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Lemma 10. -/
theorem lucasPoly_mul_sub_mul (n : ℕ) :
    lucasPoly (2 * n) * lucasPoly (n + 2) -
        lucasPoly (2 * n + 2) * lucasPoly n =
      (-1) ^ n * lucasPoly 2 * MvPolynomial.X 1 ^ n * lucasPoly n := by
  have shift := mul_sub_mul_shift_of_rec (X 0) (X 1) lucasPoly rfl rfl (fun _ => rfl) n n
  simp only [two_mul, lucasPoly, mul_one, mul_zero, add_zero]
  linear_combination X 0 * shift

/-- **Lucas factorial.** For a natural number $n$, the Lucas factorial $\{n\}!$ is the product
$\{n\}! = \{1\}\{2\} \cdots \{n\}$ of the Lucas polynomials $\{i\}$ in $s$ and $t$ for
$1 \le i \le n$, a polynomial with integer coefficients; in particular $\{0\}! = 1$, the empty
product. -/
@[expose] noncomputable def lucasFactorial (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∏ i ∈ Finset.Icc 1 n, lucasPoly i

/-- **Lucas analogue of the FiboCatalan identity, cleared of denominators.** Let $\{k\}$ be
the Lucas polynomials in $s$ and $t$ ($\{0\} = 0$, $\{1\} = 1$, $\{k+2\} = s\{k+1\} + t\{k\}$)
and let $\{k\}! = \{1\}\{2\} \cdots \{k\}$ be the Lucas factorial. For every natural number
$n$, in $\mathbb{Z}[s, t]$,
$$(\{2n+1\} \{2n\} \{n+2\} - \{2n+2\} \{2n+1\} \{n\}) \, \{2n\}!
= (-1)^n t^n \{2\} \{n\} \{2n+1\} \, \{2n\}!.$$

With the Lucas Catalan numbers $C_{\{k\}} = \{2k\}!/(\{k\}! \, \{k+1\}!)$, this is the identity
$$\{2n+1\} \{2n\} C_{\{n\}} - \{n+1\} \{n\} C_{\{n+1\}}
= (-1)^n t^n \{2\} \{n\} \{2n+1\} \frac{\{2n\}!}{\{n+2\}! \, \{n\}!}$$
multiplied through by $\{n+2\}! \, \{n\}!$.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Theorem 11. -/
theorem lucasCatalan_identity_mul_factorial (n : ℕ) :
    (lucasPoly (2 * n + 1) * lucasPoly (2 * n) * lucasPoly (n + 2) -
        lucasPoly (2 * n + 2) * lucasPoly (2 * n + 1) *
          lucasPoly n) * lucasFactorial (2 * n) =
      (-1) ^ n * MvPolynomial.X 1 ^ n * lucasPoly 2 *
        lucasPoly n * lucasPoly (2 * n + 1) *
        lucasFactorial (2 * n) := by
  linear_combination lucasPoly (2 * n + 1) * lucasFactorial (2 * n) * lucasPoly_mul_sub_mul n

end MathlibExt.NumberTheory.SuperFibocatalanWanted
