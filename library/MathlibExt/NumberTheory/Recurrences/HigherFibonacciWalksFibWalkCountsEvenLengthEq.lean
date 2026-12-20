/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalks
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksEvenFibWalkCountEvenLengthEqOddAddFib

/-!
# Halving the Fibonacci self-convolution at even length

`fibWalkCounts_even_length_eq` expresses the even and odd parts of the Fibonacci
self-convolution at even length in terms of the full sum and a Fibonacci number.

Source: Jan Sedlák and Antonín Slavík, "Walks in Tiled Rectangles and Self-Convolutions of
Higher-Order Fibonacci Numbers", *Journal of Integer Sequences* 29 (2026), Article 26.3.7,
Theorem 6.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted

private lemma even_odd_sum (n : ℕ) :
    evenFibWalkCount n + oddFibWalkCount n = fibWalkCount n := by
  simpa only [evenFibWalkCount, oddFibWalkCount, fibWalkCount, Nat.not_even_iff_odd] using
    Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even
      (fun j => fibQ ((j : ℤ) + 1) * fibQ ((n : ℤ) - j + 1))

/-- **Halving the Fibonacci self-convolution at even length.** Let $F_n$ denote the Fibonacci
numbers ($F_0 = 0$, $F_1 = 1$) and, for $n \ge 0$, let $v_n = \sum_{j=0}^{n} F_{j+1} F_{n-j+1}$,
and let $E_n$ and $O_n$ be the sums of the same terms $F_{j+1} F_{n-j+1}$ over the even and over
the odd integers $j$ with $0 \le j \le n$. For every integer $k \ge 1$,
$E_{2k} = (v_{2k} + F_{2k+2})/2$ and $O_{2k} = (v_{2k} - F_{2k+2})/2$.

Source: Jan Sedlák and Antonín Slavík, "Walks in Tiled Rectangles
and Self-Convolutions of Higher-Order Fibonacci Numbers",
Theorem 6. -/
theorem fibWalkCounts_even_length_eq
    (k : ℕ) (hk : 1 ≤ k) :
    evenFibWalkCount (2 * k) =
        (fibWalkCount (2 * k) + fibQ (2 * (k : ℤ) + 2)) / 2 ∧
      oddFibWalkCount (2 * k) =
        (fibWalkCount (2 * k) - fibQ (2 * (k : ℤ) + 2)) / 2
    := by
  have hsum := even_odd_sum (2 * k)
  have hparity := evenFibWalkCount_even_length_eq_odd_add_fib k hk
  constructor <;> linarith only [hsum, hparity]

/-- **Even-length Fibonacci self-convolution including length zero.**
Let $(F_n)_{n \ge 0}$ be the Fibonacci sequence with $F_0 = 0$, $F_1 = 1$ and
$F_{n+2} = F_{n+1} + F_n$ for every $n \in \mathbb{N}$. For each $n \in \mathbb{N}$, let
$v_n = \sum_{j=0}^{n} F_{j+1} F_{n-j+1}$. Let $E_n$ and $O_n$ be the sums of those terms over
$0 \le j \le n$ with $j$ even and odd, respectively. For every $k \in \mathbb{N}$,
$E_{2k} = (v_{2k} + F_{2k+2})/2$ and $O_{2k} = (v_{2k} - F_{2k+2})/2$. The sums, products,
and quotients are taken in $\mathbb{Q}$.

Source: Jan Sedlák and Antonín Slavík, *Walks in Tiled Rectangles and Self-Convolutions of
Higher-Order Fibonacci Numbers*, *Journal of Integer Sequences* 29 (2026), Article 26.3.7,
[Theorem 6, equation (21), p. 12](https://cs.uwaterloo.ca/journals/JIS/VOL29/Slavik/slavik4.pdf)
for $k \ge 1$. The extension to $k = 0$ is derived here. -/
theorem fibWalkCounts_even_length_eq_all (k : ℕ) :
    evenFibWalkCount (2 * k) =
        (fibWalkCount (2 * k) + fibQ (2 * (k : ℤ) + 2)) / 2 ∧
      oddFibWalkCount (2 * k) =
        (fibWalkCount (2 * k) - fibQ (2 * (k : ℤ) + 2)) / 2 := by
  rcases k with _ | k
  · norm_num [evenFibWalkCount, oddFibWalkCount, fibWalkCount, Finset.range_one,
      Finset.filter_singleton, fibQ, Int.fib, Nat.fib]
  · exact fibWalkCounts_even_length_eq (k + 1) (by omega)

end MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted
