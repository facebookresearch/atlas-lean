/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.TotientSqrtLowerBound
import Mathlib.Tactic

/-!
# The exact square - root threshold for Euler's totient

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=124),
  April 2018 draft, Theorem 9.5, p. 124, and the calculation on p. 122.
-/

namespace Nat

private theorem odd_basic {m : ℕ} (hm : Odd m) : m ≤ m.totient ^ 2 := by
  have he := MetaMathlibExt.sqrt_half_le_totient (2 * m)
  rw [Real.sqrt_le_left (by positivity), Nat.totient_mul (Nat.coprime_two_left.mpr hm)] at he
  norm_num at he
  exact_mod_cast he

private theorem odd_strong (m : ℕ) (hm : Odd m) (hm₅ : 5 ≤ m) : 2 * m ≤ m.totient ^ 2 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hp₂ := hp.two_le
    by_cases H : p = 2
    · subst p; rw [pow_succ, Nat.odd_mul] at hm
      exact ((show ¬ Odd (2 : ℕ) by decide) hm.2).elim
    have hp₃ : 3 ≤ p := by omega
    rw [Nat.totient_prime_pow_succ hp, pow_succ]
    suffices hh : 2 * p ≤ p ^ j * (p - 1) ^ 2 by
      calc 2 * (p ^ j * p) = p ^ j * (2 * p) := by ring
           _ ≤ p ^ j * (p ^ j * (p - 1) ^ 2) := Nat.mul_le_mul_left _ hh
           _ = (p ^ j * (p - 1)) ^ 2 := by ring
    have hp' : p - 1 + 1 = p := by omega
    rcases j with _ | j
    · simp at hm₅ ⊢; nlinarith
    · have hlarge : p ≤ p ^ (j + 1) := Nat.le_self_pow (by omega) _
      nlinarith [Nat.mul_le_mul hlarge (show 2 ≤ (p - 1) ^ 2 by nlinarith)]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨h₁, h₂⟩ := Nat.odd_mul.mp hm
    rw [Nat.totient_mul hc, mul_pow]
    by_cases H : 5 ≤ a
    · simpa [Nat.mul_assoc] using Nat.mul_le_mul (ia h₁ H) (odd_basic h₂)
    · have ha₃ : a = 3 := by have := Nat.odd_iff.mp h₁; omega
      have hb₅ : 5 ≤ b := by
        by_contra! hh
        have eb : b = 3 := by have := Nat.odd_iff.mp h₂; omega
        subst a; subst b; exact (by decide : ¬ Nat.Coprime 3 3) hc
      simpa [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul (odd_basic h₁) (ib h₂ hb₅)

/-- **Square-root bound for the totient with its exact exceptions.** Among natural numbers,
$\sqrt n\le\varphi(n)$ holds precisely when $n$ is neither $2$ nor $6$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=124),
April 2018 draft, Theorem 9.5, p. 124, states the inequality for $n>6$; the classification
of all smaller values is derived here. -/
public theorem sqrt_le_totient_iff (n : ℕ) :
    Real.sqrt n ≤ n.totient ↔ n ≠ 2 ∧ n ≠ 6 := by
  rw [Real.sqrt_le_left (by positivity)]
  norm_cast
  by_cases hn : n ≤ 6
  · interval_cases n <;> decide
  have hgood : n ≤ n.totient ^ 2 := by
    obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by decide)
    have ho : Odd m := Nat.odd_iff.mpr (by omega)
    have hc := (Nat.coprime_two_left.mpr ho).pow_left e
    rw [he, Nat.totient_mul hc, mul_pow]
    rcases e with _ | _ | e
    · simpa using odd_basic ho
    · have hm₅ : 5 ≤ m := by have := Nat.odd_iff.mp ho; norm_num at he; omega
      simpa using odd_strong m ho hm₅
    · apply Nat.mul_le_mul _ (odd_basic ho)
      rw [Nat.totient_prime_pow_succ Nat.prime_two]; norm_num
      have H := Nat.one_le_two_pow (n := e)
      rw [pow_succ, pow_succ]; nlinarith
  exact iff_of_true hgood (by omega)

/-- **Small values of Euler's totient.** The positive integers with $\varphi(n)\le5$ are
$1,2,3,4,5,6,8,10,12$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=122),
April 2018 draft, §9.2, p. 122, displayed list following Proposition 9.1. -/
public theorem totient_le_five_iff {n : ℕ} (hn : 0 < n) :
    n.totient ≤ 5 ↔ n ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by
  by_cases H : n ≤ 25
  · interval_cases n <;> decide
  · have h := (sqrt_le_totient_iff n).mpr (by omega)
    rw [Real.sqrt_le_left (by positivity)] at h
    have he : n ≤ n.totient ^ 2 := by exact_mod_cast h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h; exfalso; nlinarith
    · omega

end Nat
