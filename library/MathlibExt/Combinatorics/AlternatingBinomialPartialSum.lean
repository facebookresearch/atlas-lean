/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-- **Alternating binomial sums of partial sums.** For every sequence $a_0, a_1, a_2, \dots$ of
complex numbers and every natural number $n$,
$$\sum_{k=0}^{n} (-1)^k \binom{n}{k} \sum_{j=1}^{k} a_j =
\sum_{k=0}^{n-1} (-1)^{k+1} \binom{n-1}{k} a_{k+1},$$
where an empty sum is $0$, so both sides vanish when $n = 0$.

Source: Necdet Batır and Anthony Sofo, "A Unified Treatment of Certain
Classes of Combinatorial Identities," Journal of Integer Sequences 24
(2021), Article 21.3.2, Theorem A.
Proves `Wanted` entry `alternating_binomial_partial_sum`. -/
theorem alternating_binomial_partial_sum
    (a : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * (∑ j ∈ Finset.Icc 1 k, a j)) =
    ∑ k ∈ Finset.range n,
      (-1 : ℂ) ^ (k + 1) * (Nat.choose (n - 1) k : ℂ) * a (k + 1) := by
  obtain _ | m := n
  · simp
  have partial_sum : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ k * (Nat.choose (m + 1) k : ℂ) * (∑ j ∈ Finset.Icc 1 k, a j) =
      ∑ k ∈ Finset.range N, (-1 : ℂ) ^ (k + 1) * (Nat.choose m k : ℂ) * a (k + 1) +
        (-1 : ℂ) ^ N * (Nat.choose m N : ℂ) * ∑ j ∈ Finset.Icc 1 N, a j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ N,
        Finset.sum_Icc_succ_top (by omega), Nat.choose_succ_succ', Nat.cast_add]
      ring
  simpa using partial_sum (m + 1)

end MetaMathlibExt
