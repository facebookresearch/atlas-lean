/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp

/-!
# Meromorphic Stirling and Bessel numbers

This file formalizes the two explicit identifications in Schork,
*On Generalized Stirling Numbers and Normal Ordering*:
<https://cs.uwaterloo.ca/journals/JIS/VOL15/Schork/schork2.tex>.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The meromorphic Stirling numbers $S_{2;-1}(n,k)$.** For natural numbers $n$ and $k$ with
$1 \le k \le n$, the meromorphic Stirling number $S_{2;-1}(n,k)$ is the rational number
$$S_{2;-1}(n,k) = \frac{(-1)^{n-k}\,(n-1)!}{2^{n-k}\,(k-1)!}\binom{2n-k-1}{n-1}.$$

For other $n$ and $k$ the same expression is evaluated with natural-number subtraction truncated
at $0$.

Source: Schork, On Generalized Stirling Numbers and Normal Ordering, StirW1 formula; concept
`meromorphic Stirling number` (`jis_sem_0210f8899dc06a2d15855412`), source
`jis_source_f3006b7ef496c012bfca9644`, statement `jis_9901739ac9112adc8aea1afb`, required clause
`first_meromorphic`. Defined independently from the Bessel side. -/
public def meromorphicStirlingFirst (n k : ℕ) : ℚ :=
  (((-1 : ℚ) ^ (n - k) * (((n - 1).factorial : ℕ) : ℚ)) /
    (((2 : ℚ) ^ (n - k)) * ((((k - 1).factorial : ℕ)) : ℚ))) *
    (((Nat.choose (2 * n - k - 1) (n - 1) : ℕ)) : ℚ)

/-- **The meromorphic Stirling numbers $S_{-1;1}(n,k)$.** For natural numbers $n$ and $k$ with
$k \le n \le 2k$, the meromorphic Stirling number $S_{-1;1}(n,k)$ is the rational number
$$S_{-1;1}(n,k) = \frac{(2n-2k)!}{2^{n-k}\,(n-k)!}\binom{n}{2k-n}.$$

For other $n$ and $k$ the same expression is evaluated with natural-number subtraction truncated
at $0$.

Source: Schork, On Generalized Stirling Numbers and Normal Ordering, StirW2 formula; concept
`meromorphic Stirling number` (`jis_sem_0210f8899dc06a2d15855412`), source
`jis_source_f3006b7ef496c012bfca9644`, statement `jis_9901739ac9112adc8aea1afb`, required clause
`second_meromorphic`. Defined independently from the Bessel side. -/
public def meromorphicStirlingSecond (n k : ℕ) : ℚ :=
  ((((2 * n - 2 * k).factorial : ℕ)) : ℚ) /
    (((2 : ℚ) ^ (n - k)) * ((((n - k).factorial : ℕ)) : ℚ)) *
    (((Nat.choose n (2 * k - n) : ℕ)) : ℚ)

/-- **Bessel numbers of the first kind.** For natural numbers $n$ and $k$ with $1 \le k \le n$, the
Bessel number of the first kind is the rational number
$$b(n,k) = \frac{(-1)^{n-k}\,(2n-k-1)!}{2^{n-k}\,(k-1)!\,(n-k)!}.$$

For other $n$ and $k$ the same expression is evaluated with natural-number subtraction truncated
at $0$.

Source: Schork, On Generalized Stirling Numbers and Normal Ordering, Bessfirst formula; concept
`meromorphic Stirling number` (`jis_sem_0210f8899dc06a2d15855412`), source
`jis_source_f3006b7ef496c012bfca9644`, statement `jis_9901739ac9112adc8aea1afb`, required clause
`first_bessel`. Defined independently from the meromorphic side. -/
public def besselNumberFirst (n k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (n - k) * ((((2 * n - k - 1).factorial : ℕ)) : ℚ)) /
    (((2 : ℚ) ^ (n - k)) * ((((k - 1).factorial : ℕ)) : ℚ) *
      ((((n - k).factorial : ℕ)) : ℚ))

/-- **Bessel numbers of the second kind.** For natural numbers $n$ and $k$ with $k \le n \le 2k$,
the Bessel number of the second kind is the rational number
$$B(n,k) = \frac{n!}{2^{n-k}\,(2k-n)!\,(n-k)!}.$$

For other $n$ and $k$ the same expression is evaluated with natural-number subtraction truncated
at $0$.

Source: Schork, On Generalized Stirling Numbers and Normal Ordering, Besssecond formula; concept
`meromorphic Stirling number` (`jis_sem_0210f8899dc06a2d15855412`), source
`jis_source_f3006b7ef496c012bfca9644`, statement `jis_9901739ac9112adc8aea1afb`, required clause
`second_bessel`. Defined independently from the meromorphic side. -/
public def besselNumberSecond (n k : ℕ) : ℚ :=
  ((((n.factorial : ℕ))) : ℚ) /
    (((2 : ℚ) ^ (n - k)) * ((((2 * k - n).factorial : ℕ)) : ℚ) *
      ((((n - k).factorial : ℕ)) : ℚ))

/-- **First identification of meromorphic Stirling and Bessel numbers.** For all natural numbers
$n$ and $k$ with $1 \le k \le n$, the meromorphic Stirling number $S_{2;-1}(n,k)$ equals the
Bessel number of the first kind $b(n,k)$.

Source: concept `meromorphic Stirling number` (`jis_sem_0210f8899dc06a2d15855412`),
source `jis_source_f3006b7ef496c012bfca9644`, statement `jis_9901739ac9112adc8aea1afb`,
required clause `first_identification`. -/
public theorem meromorphicStirlingFirst_eq_besselNumberFirst
    (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) :
    meromorphicStirlingFirst n k = besselNumberFirst n k := by
  have hle : n - 1 ≤ 2 * n - k - 1 := by omega
  have hsub : 2 * n - k - 1 - (n - 1) = n - k := by
    rw [Nat.sub_sub_sub_cancel_right (h1.trans h2)]
    omega
  rw [meromorphicStirlingFirst, besselNumberFirst, Nat.cast_choose ℚ hle, hsub]
  field_simp [Nat.factorial_ne_zero]

/-- **Second identification of meromorphic Stirling and Bessel numbers.** For all natural numbers
$n$ and $k$ with $k \le n \le 2k$, the meromorphic Stirling number $S_{-1;1}(n,k)$ equals the
Bessel number of the second kind $B(n,k)$.

Source: concept `meromorphic Stirling number` (`jis_sem_0210f8899dc06a2d15855412`),
source `jis_source_f3006b7ef496c012bfca9644`, statement `jis_9901739ac9112adc8aea1afb`,
required clause `second_identification`. -/
public theorem meromorphicStirlingSecond_eq_besselNumberSecond
    (n k : ℕ) (h1 : n ≤ 2 * k) (h2 : k ≤ n) :
    meromorphicStirlingSecond n k = besselNumberSecond n k := by
  have hle : 2 * k - n ≤ n := by omega
  have hsub : n - (2 * k - n) = 2 * n - 2 * k := by omega
  rw [meromorphicStirlingSecond, besselNumberSecond, Nat.cast_choose ℚ hle, hsub]
  field_simp [Nat.factorial_ne_zero]

end

end MetaMathlibExt
