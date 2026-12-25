/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Half-period symmetry of the repetend of $1/n$

Let $n$ be a natural number whose unit group $(\mathbb{Z}/n\mathbb{Z})^\times$ is cyclic, let
$L > 0$ be even, and let $b < n$ be a natural number of multiplicative order $L$ modulo $n$. Then
$b^{j+L/2} \bmod n = n - (b^j \bmod n)$ for every $j$, and the base-$b$ digits
$r_m = \lfloor b^{m+1}/n \rfloor \bmod b$ of $1/n$ satisfy $r_j + r_{j+L/2} = r_{L/2}$
(`pow_add_half_mod_eq_and_digit_add`).
-/

namespace MetaMathlibExt

/-- **Half-period symmetry of the repetend of $1/n$.** Let $n$ be a natural number whose unit
group $(\mathbb{Z}/n\mathbb{Z})^\times$ is cyclic, let $L > 0$ be even, and let $b < n$ be a
natural number whose multiplicative order modulo $n$ is $L$. For natural numbers $m$ write
$b_m = b^m \bmod n$ and $r_m = \lfloor b^{m+1}/n \rfloor \bmod b$, the $m$-th base-$b$ digit of
$1/n$. Then for every natural number $j$ we have $b_{j+L/2} = n - b_j$ and
$r_j + r_{j+L/2} = r_{L/2}$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 29 (`integers-2025-A26-lem-29`). -/
public theorem pow_add_half_mod_eq_and_digit_add (n L b j : ℕ) [IsCyclic (ZMod n)ˣ]
    (hL : Even L) (hL0 : 0 < L) (hbn : b < n) (hb : orderOf (b : ZMod n) = L) :
    b ^ (j + L / 2) % n = n - b ^ j % n ∧
      b ^ (j + 1) / n % b + b ^ (j + L / 2 + 1) / n % b = b ^ (L / 2 + 1) / n % b := by
  -- Write `L = h + h`, so that `h = L / 2`.
  obtain ⟨h, rfl⟩ := hL
  have hh : 0 < h := by omega
  rw [show (h + h) / 2 = h by omega]
  have hpow : (b : ZMod n) ^ (h + h) = 1 := by rw [← hb]; exact pow_orderOf_eq_one _
  have hne : (b : ZMod n) ^ h ≠ 1 := by
    intro h1
    have := orderOf_le_of_pow_eq_one hh h1
    omega
  -- `b ^ h` squares to `1` without being `1`, which forces `2 < n`.
  have hn2 : 2 < n := by
    by_contra hle
    rw [not_lt] at hle
    interval_cases n
    · omega
    · exact hne (Subsingleton.elim _ _)
    · have hsq : ((b : ZMod 2) ^ h) ^ 2 = 1 := by rw [← pow_mul, mul_two]; exact hpow
      generalize (b : ZMod 2) ^ h = u at hsq hne
      fin_cases u
      · exact absurd hsq (by decide)
      · exact hne rfl
  have : Fact (2 < n) := ⟨hn2⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hunit : IsUnit (b : ZMod n) := IsUnit.of_pow_eq_one hpow (by omega)
  -- In the cyclic group of units, `b ^ h` is the unique element of order two, namely `-1`.
  have hneg : (b : ZMod n) ^ h = -1 := by
    classical
    set U : (ZMod n)ˣ := hunit.unit ^ h with hUdef
    have hUval : (U : ZMod n) = (b : ZMod n) ^ h := by simp [U]
    have hU2 : U ^ 2 = 1 := by
      ext
      rw [Units.val_pow_eq_pow_val, hUval, ← pow_mul, mul_two, hpow, Units.val_one]
    have hU1 : U ≠ 1 := fun h1 => hne (by rw [← hUval, h1, Units.val_one])
    have hm1 : (-1 : (ZMod n)ˣ) ≠ 1 := fun h1 =>
      ZMod.neg_one_ne_one (by simpa using congrArg Units.val h1)
    by_contra hUm
    have hUm' : U ≠ -1 := fun h1 => hUm (by rw [← hUval, h1, Units.val_neg, Units.val_one])
    have hcard := IsCyclic.card_pow_eq_one_le (α := (ZMod n)ˣ) (n := 2) (by norm_num)
    have hsub : ({1, -1, U} : Finset (ZMod n)ˣ) ⊆ Finset.univ.filter (fun a => a ^ 2 = 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hU2]
    have h3 : ({1, -1, U} : Finset (ZMod n)ˣ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hUm')]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hm1, Ne.symm hU1⟩
    have := Finset.card_le_card hsub
    omega
  have hn0 : 0 < n := by omega
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · exfalso
      rw [Nat.cast_zero, zero_pow (by omega)] at hpow
      exact zero_ne_one hpow
    · exact hpos
  -- Part 1: the remainders half a period apart add up to `n`.
  have half (m : ℕ) : b ^ (m + h) % n = n - b ^ m % n := by
    have hz : ((b ^ (m + h) % n + b ^ m % n : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow, pow_add,
        hneg]
      ring
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hlt1 := Nat.mod_lt (b ^ (m + h)) hn0
    have hlt2 := Nat.mod_lt (b ^ m) hn0
    have hpos : b ^ m % n ≠ 0 := by
      intro h0
      have h1 : ((b ^ m % n : ℕ) : ZMod n) = 0 := by rw [h0, Nat.cast_zero]
      rw [ZMod.natCast_mod, Nat.cast_pow] at h1
      exact (hunit.pow m).ne_zero h1
    obtain ⟨k, hk⟩ := hdvd
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  refine ⟨half j, ?_⟩
  -- Part 2: digits. With `c m = b ^ m % n`, the digit `b ^ (m + 1) / n % b` is `b * c m / n`.
  have digit (m : ℕ) : b ^ (m + 1) / n % b = b * (b ^ m % n) / n := by
    have hsplit : b ^ (m + 1) = b * (b ^ m % n) + n * (b * (b ^ m / n)) := by
      have := Nat.mod_add_div (b ^ m) n
      calc b ^ (m + 1) = b * b ^ m := by ring
        _ = b * (b ^ m % n + n * (b ^ m / n)) := by rw [this]
        _ = _ := by ring
    have hlt : b * (b ^ m % n) / n < b := by
      rw [Nat.div_lt_iff_lt_mul hn0]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hn0) hb0
    rw [hsplit, Nat.add_mul_div_left _ _ hn0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  -- One long-division step: `n * (b * c m / n) + c (m + 1) = b * c m`.
  have step (m : ℕ) : n * (b * (b ^ m % n) / n) + b ^ (m + 1) % n = b * (b ^ m % n) := by
    have := Nat.div_add_mod (b * (b ^ m % n)) n
    rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ'] at this
  -- By Part 1, `c h = n - 1` and `c (h + 1) = n - b`; both digit sums then equal `b - 1`.
  have h0 : b ^ h % n = n - 1 := by
    have := half 0
    rwa [zero_add, pow_zero, Nat.one_mod_eq_one.mpr (by omega : n ≠ 1)] at this
  have h01 : b ^ (h + 1) % n = n - b := by
    have := half 1
    rwa [show 1 + h = h + 1 by ring, pow_one, Nat.mod_eq_of_lt hbn] at this
  rw [digit, digit, digit, half j, h0]
  have e1 := step j
  have e2 := step (j + h)
  have e3 := step h
  rw [show j + h + 1 = j + 1 + h by ring, half j, half (j + 1)] at e2
  rw [h0, h01] at e3
  have hj := Nat.mod_lt (b ^ j) hn0
  have hj1 := Nat.mod_lt (b ^ (j + 1)) hn0
  set A := b * (b ^ j % n) / n
  set B := b * (n - b ^ j % n) / n
  set C := b * (n - 1) / n
  -- Cancel `n` in the two step identities.
  have hAB : A + B + 1 = b := by
    have : n * (A + B + 1) = n * b := by
      zify [hj.le, hj1.le] at e1 e2 ⊢
      linear_combination e1 + e2
    exact Nat.eq_of_mul_eq_mul_left hn0 this
  have hC : C + 1 = b := by
    have : n * (C + 1) = n * b := by
      zify [hbn.le, (show 1 ≤ n by omega)] at e3 ⊢
      linear_combination e3
    exact Nat.eq_of_mul_eq_mul_left hn0 this
  omega

end MetaMathlibExt
