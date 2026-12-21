/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMemLucasIndexDivisibleSetIffChain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for Smyth's description of the indices `n` with `n ∣ U_n`

For the Fibonacci numbers, $(P, Q) = (1, -1)$ and $D = 5$, the number $12$ is admissible, the
chain $(2)$ from $12$ gives $24$, since $2 \mid D U_{12} = 5 \cdot 144$, and the chain $(5)$ from
$1$ gives $5$. For $(P, Q) = (3, 1)$ the number $6$ is admissible. For $(P, Q) = (3, 2)$, where
$U_n = 2^n - 1$ and $D = 1$, the set $T(U)$ is $\{1\}$, so $3 \notin T(U)$. The degenerate coprime
pair $(P, Q) = (2, 1)$, where $U_n = n$ and $D = 0$, is covered by the theorem for every coprime
pair: the chain $(2, 2, 2)$ from $1$ gives $8$.

## References

* C. Smyth, *The Terms in Lucas Sequences Divisible by Their Indices*, Journal of Integer
  Sequences 13 (2010), Article 10.2.4, Theorem 1.
* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 4.1.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageMemLucasIndexDivisibleSetIffChain

open MetaMathlibExt

-- The same argument as the private `nondegenerate` of the tests of
-- `LucasPeriodAverageLucasPeriodSetEqLucasIndexDivisibleSet`.
private theorem nondegenerate (params : LucasSequenceParams)
    (hp : params.p = params.q + 1) (hq : 1 < params.q) :
    IsNondegenerateLucasPair params.p params.q := by
  have hnot : ¬ IsOfFinOrder (params.q : ℂ) := by
    intro h
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have hi : params.q ^ n = 1 := by exact_mod_cast hpow
    have hgt := one_lt_pow₀ hq hn.ne'
    omega
  refine ⟨params.q_ne_zero, fun α β hs hm => ?_⟩
  have hs' : α + β = (params.q : ℂ) + 1 := by rw [hp] at hs; simpa using hs
  have hr : (α - params.q) * (α - 1) = 0 := by linear_combination α * hs' - hm
  rcases mul_eq_zero.mp hr with h | h
  · have ha : α = params.q := sub_eq_zero.mp h
    have hb : β = 1 := by rw [ha] at hs'; linear_combination hs'
    simpa only [ha, hb, div_one] using hnot
  · have ha : α = 1 := sub_eq_zero.mp h
    have hb : β = params.q := by rw [ha] at hs'; linear_combination hs'
    rw [ha, hb, one_div]
    intro hf
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    apply hnot
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨n, hn, by simpa only [inv_pow, inv_eq_one] using hpow⟩

private def fibParams : LucasSequenceParams := ⟨1, -1, by decide⟩
private def sixParams : LucasSequenceParams := ⟨3, 1, by decide⟩
private def mersenneParams : LucasSequenceParams := ⟨3, 2, by decide⟩
private def linearParams : LucasSequenceParams := ⟨2, 1, by decide⟩

private theorem fib_twelve : 12 ∈ lucasIndexDivisibleSet fibParams :=
  (mem_lucasIndexDivisibleSet_iff_chain_of_isCoprime fibParams isCoprime_one_left).1 12
    (Or.inr (Or.inr ⟨Or.inl (by decide), by decide, rfl⟩))

private theorem fib_twenty_four : 24 ∈ lucasIndexDivisibleSet fibParams := by
  refine ((mem_lucasIndexDivisibleSet_iff_chain_of_isCoprime fibParams isCoprime_one_left).2.1
    24).mpr ⟨12, [2], Or.inr (Or.inr ⟨Or.inl (by decide), by decide, rfl⟩), ?_, rfl⟩
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  exact ⟨Nat.prime_two, by norm_num [lucasU, fibParams]⟩

private theorem fib_five : 5 ∈ lucasIndexDivisibleSet fibParams := by
  refine ((mem_lucasIndexDivisibleSet_iff_chain_of_isCoprime fibParams isCoprime_one_left).2.1
    5).mpr ⟨1, [5], Or.inl rfl, ?_, rfl⟩
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  exact ⟨Nat.prime_five, by norm_num [lucasU, fibParams]⟩

private theorem six_admissible : 6 ∈ lucasIndexDivisibleSet sixParams :=
  (mem_lucasIndexDivisibleSet_iff_chain_of_isCoprime sixParams isCoprime_one_right).1 6
    (Or.inr (Or.inl ⟨by decide, Or.inr (by decide), rfl⟩))

private theorem mersenne_three : 3 ∉ lucasIndexDivisibleSet mersenneParams := by
  intro h
  have hcop : IsCoprime mersenneParams.p mersenneParams.q :=
    ⟨1, -1, by norm_num [mersenneParams]⟩
  have := ((mem_lucasIndexDivisibleSet_iff_chain mersenneParams
    (nondegenerate mersenneParams rfl (by decide)) hcop).2.2.2 (by decide) 3).mp h
  omega

private theorem linear_eight : 8 ∈ lucasIndexDivisibleSet linearParams := by
  refine ((mem_lucasIndexDivisibleSet_iff_chain_of_isCoprime linearParams
    isCoprime_one_right).2.1 8).mpr ⟨1, [2, 2, 2], Or.inl rfl, ?_, rfl⟩
  intro i hi
  have hD : linearParams.p ^ 2 - 4 * linearParams.q = 0 := by decide
  refine ⟨?_, by rw [hD, zero_mul]; exact dvd_zero _⟩
  have hi' : i < 3 := by simpa using hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> exact Nat.prime_two

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageMemLucasIndexDivisibleSetIffChain
