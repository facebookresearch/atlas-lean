/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathlibExt.NumberTheory.Recurrences.CohnSquareFibonacci
import MathlibExt.NumberTheory.Recurrences.SquareFibonacciLucas
import Mathlib.Tactic

/-!
# Fibonacci and Lucas numbers that are sums of initial cubes

## References

* L. Szalay, [*Some polynomial values in binary recurrences*](https://revistas.unal.edu.co/index.php/recolma/article/download/33819/33865),
  Revista Colombiana de Matemáticas 35 (2001), Theorem 3, p. 102, with proof on p. 104.
-/

namespace MetaMathlibExt

private theorem initial_cubes (x : ℕ) :
    (∑ j ∈ Finset.range x, (j + 1) ^ 3) = (∑ j ∈ Finset.range x, (j + 1)) ^ 2 ∧
    2 * (∑ j ∈ Finset.range x, (j + 1)) = x * (x + 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    simp only [Finset.sum_range_succ, ih.1]
    constructor
    · nlinarith only [congrArg (fun t : ℕ ↦ t * (x + 1)) ih.2]
    · nlinarith only [ih.2]

/-- **Initial cube sums in the Fibonacci sequence.** The only nonempty sum $1^3+\cdots+x^3$
that is a Fibonacci number is $1=F_1=F_2$. The empty sum is $F_0$.

Source: L. Szalay, [*Some polynomial values in binary recurrences*](https://revistas.unal.edu.co/index.php/recolma/article/download/33819/33865),
Theorem 3, p. 102 (proof, p. 104), gives $x=1$ for $x\ge 1$. The empty-sum case is included
here. -/
public theorem fib_eq_sum_initial_cubes_iff (n x : ℕ) :
    Nat.fib n = ∑ j ∈ Finset.range x, (j + 1) ^ 3 ↔
      (n = 0 ∧ x = 0) ∨ ((n = 1 ∨ n = 2) ∧ x = 1) := by
  constructor
  · intro h
    obtain ⟨hs, ht⟩ := initial_cubes x
    have H := h.trans hs
    have hn : n ≤ 12 := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · decide
      · have := cohn_square_fibonacci n _ hp H; omega
    have hx : x ≤ 5 := by
      have hf := Nat.fib_mono hn
      have : Nat.fib 12 = 144 := by decide
      have hT : (∑ j ∈ Finset.range x, (j + 1)) ≤ 12 := by nlinarith
      by_contra! hc; nlinarith only [ht, hT, hc]
    interval_cases n <;> interval_cases x <;> revert h <;> decide +kernel
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

/-- **Initial cube sums in the Lucas sequence.** A nonnegative index and cutoff satisfy
$L_n=1^3+\cdots+x^3$ exactly when $n=x=1$.

Source: L. Szalay, [*Some polynomial values in binary recurrences*](https://revistas.unal.edu.co/index.php/recolma/article/download/33819/33865),
Theorem 3, p. 102 (proof, p. 104), gives $x=1$ for $x\ge 1$. The case $x=0$ is ruled out here. -/
public theorem lucasNumber_eq_sum_initial_cubes_iff (n x : ℕ) :
    lucasNumber n = ∑ j ∈ Finset.range x, (j + 1) ^ 3 ↔ n = 1 ∧ x = 1 := by
  constructor
  · intro h
    obtain ⟨hs, ht⟩ := initial_cubes x
    have H := h.trans hs
    have hn : n ≤ 3 := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · decide
      · have := cohn_square_lucas n _ hp H; omega
    have hl : lucasNumber n ≤ 4 := by interval_cases n <;> decide
    have hx : x ≤ 1 := by
      have hT : (∑ j ∈ Finset.range x, (j + 1)) ≤ 2 := by nlinarith
      by_contra! hc; nlinarith only [ht, hT, hc]
    interval_cases n <;> interval_cases x <;> revert h <;> decide +kernel
  · rintro ⟨rfl, rfl⟩; decide

end MetaMathlibExt
