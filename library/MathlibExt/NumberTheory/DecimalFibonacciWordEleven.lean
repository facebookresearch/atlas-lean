/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Divisibility by eleven in decimal Fibonacci words

## References

* W. Stein, [*Elementary Number Theory: Primes, Congruences, and Secrets*](https://wstein.org/ent/ent.pdf#page=52),
  January 23, 2017, Exercise 2.9, p. 45 (1998 Putnam Competition).
-/

namespace Nat

/-- **Decimal Fibonacci words.** The digit strings begin $0,1,10,101,10110$; each new word is
obtained by concatenating the previous word and its predecessor, in that order. Digits are
stored most significant first, and index $k$ denotes Stein's word $a_{k+1}$.

Source: posed as an exercise in W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=52),
January 23, 2017, Exercise 2.9, p. 45. -/
@[expose] public def decimalFibWord : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1]
  | k + 2 => decimalFibWord (k + 1) ++ decimalFibWord k

private def res (k : ℕ) : ZMod 11 := (ofDigits 10 (decimalFibWord k).reverse : ℕ)
private def scale (k : ℕ) : ZMod 11 := 10 ^ (decimalFibWord k).length

private theorem word_rec (k : ℕ) :
    res (k + 2) = res k + scale k * res (k + 1) ∧ scale (k + 2) = scale k * scale (k + 1) := by
  simp only [res, scale, decimalFibWord, List.reverse_append, ofDigits_append,
    List.length_reverse, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    List.length_append, pow_add, mul_comm]
  trivial

private theorem period (k : ℕ) : res (k + 6) = res k ∧ scale (k + 6) = scale k := by
  induction k using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more k h₀ h₁ =>
    rw [show k + 2 + 6 = k + 6 + 2 by omega, (word_rec (k + 6)).1, (word_rec k).1,
      (word_rec (k + 6)).2, (word_rec k).2]
    rw [show k + 6 + 1 = k + 1 + 6 by omega, h₀.1, h₀.2, h₁.1, h₁.2]; simp

/-- **Eleven divides every sixth decimal Fibonacci word.** For each positive integer $n$, let
$a_n$ be the decimal value of the $n$th word, counting the initial word $0$ as the first.
Then $11\mid a_n$ if and only if $n\equiv1\pmod6$.

Source: posed as an exercise in W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=52),
January 23, 2017, Exercise 2.9(b), p. 45, attributed to the 1998 Putnam Competition. -/
public theorem eleven_dvd_decimalFibWord_iff {n : ℕ} (hn : 0 < n) :
    11 ∣ ofDigits 10 (decimalFibWord (n - 1)).reverse ↔ n % 6 = 1 := by
  have hp : Function.Periodic res 6 := fun k ↦ (period k).1
  have ht : ∀ i : Fin 6, res i.val = 0 ↔ i.val = 0 := by decide +kernel
  rw [← ZMod.natCast_eq_zero_iff]; change res (n - 1) = 0 ↔ _
  rw [← hp.map_mod_nat (n - 1)]
  have H := ht ⟨(n - 1) % 6, Nat.mod_lt _ (by decide)⟩
  change (res ((n - 1) % 6) = 0 ↔ (n - 1) % 6 = 0) at H
  rw [H]; omega

end Nat
