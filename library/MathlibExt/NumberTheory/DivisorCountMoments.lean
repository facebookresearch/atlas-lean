/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Moments of truncated prime-divisor counts

## References

* T. Tao, *254A, Notes 1: Elementary multiplicative number theory*, §4.
-/

namespace Nat
open Finset

/-- **First two moments of a truncated divisor count.** For a finite set $S$ of natural numbers
let $w(n)$ count the elements of $S$ dividing $n$. On $1\le n\le N$, the sum of $w(n)$ is the
sum of $\lfloor N/p\rfloor$ over $p\in S$, and the sum of $w(n)^2$ is the sum of
$\lfloor N/\operatorname{lcm}(p,q)\rfloor$ over ordered pairs in $S^2$. In particular this
applies to the number of distinct prime factors in a chosen range.

Source: T. Tao, [*254A, Notes 1: Elementary multiplicative number theory*](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/), §4, rearrangements before and after (58), 23 November 2014. The arbitrary finite set version is derived here. -/
public theorem divisor_count_moments (S : Finset ℕ) (N : ℕ) :
    (∑ n ∈ range N, (S.filter (· ∣ n + 1)).card) = ∑ p ∈ S, N / p ∧
    (∑ n ∈ range N, (S.filter (· ∣ n + 1)).card ^ 2) = ∑ p ∈ S, ∑ q ∈ S, N / p.lcm q := by
  have count (p : ℕ) : (∑ n ∈ range N, if p ∣ n+1 then 1 else 0) = N/p := by
    rw [← Finset.card_filter, Nat.card_multiples]
  constructor
  · simp only [Finset.card_filter]; rw [sum_comm]; simp_rw [count]
  · simp only [Finset.card_filter, sq, sum_mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro p _; rw [sum_comm]
    apply sum_congr rfl; intro q _; rw [← count (p.lcm q)]
    apply sum_congr rfl; intro n _
    by_cases hp : p ∣ n+1 <;> by_cases hq : q ∣ n+1 <;> simp [Nat.lcm_dvd_iff, hp, hq]

end Nat
