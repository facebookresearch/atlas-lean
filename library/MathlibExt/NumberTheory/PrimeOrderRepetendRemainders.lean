/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The nonidentity remainders in a prime-order repetend

Multiplication by an $L$-th root of unity permutes the $L$-th roots. When $L$ is prime,
all of these roots except one have order $L$.
-/

namespace MetaMathlibExt

/-- **Long-division remainders and small bases of prime order.** Let $n$ and $L$ be primes and
let $b$ be a natural number of multiplicative order $L$ modulo $n$. Suppose $m = 1$, or
$2 \le m \le n - 1$ and $m$ has multiplicative order $L$ modulo $n$. Then removing $1$ from the
set of remainders $\{m b^j \bmod n : 0 \le j < L\}$ leaves exactly the set of integers $a$ with
$2 \le a \le n - 1$ whose multiplicative order modulo $n$ is $L$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Corollary 2 (`integers-2025-A26-cor-2`). -/
public theorem long_division_remainders_erase_one_eq_small_bases (n L b m : ℕ)
    (hn : n.Prime) (hL : L.Prime) (hb : orderOf (b : ZMod n) = L)
    (hm : m = 1 ∨ (m ∈ Finset.Icc 2 (n - 1) ∧ orderOf (m : ZMod n) = L)) :
    ((Finset.range L).image fun j => m * b ^ j % n).erase 1 =
      (Finset.Icc 2 (n - 1)).filter fun a : ℕ => orderOf (a : ZMod n) = L := by
  let : Fact n.Prime := ⟨hn⟩
  let : Fact L.Prime := ⟨hL⟩
  let : NeZero L := ⟨hL.ne_zero⟩
  have hB : IsPrimitiveRoot (b : ZMod n) L := IsPrimitiveRoot.iff_orderOf.mpr hb
  have hM : (m : ZMod n) ^ L = 1 := by
    rcases hm with rfl | ⟨_, ho⟩
    · simp
    · rw [← ho, pow_orderOf_eq_one]
  have hM₀ : (m : ZMod n) ≠ 0 := by
    intro e
    simp [e, hL.ne_zero] at hM
  ext a
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨ha₁, j, _, rfl⟩
    have hpow : ((m : ZMod n) * (b : ZMod n) ^ j) ^ L = 1 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm j L, pow_mul, hB.pow_eq_one, one_pow, hM, one_mul]
    have hcast : ((m * b ^ j % n : ℕ) : ZMod n) = (m : ZMod n) * (b : ZMod n) ^ j := by simp
    have ht : m * b ^ j % n < n := Nat.mod_lt _ hn.pos
    have ha₀ : m * b ^ j % n ≠ 0 := by
      intro e
      rw [← hcast, e] at hpow
      simp [hL.ne_zero] at hpow
    refine ⟨⟨by omega, by omega⟩, orderOf_eq_prime (hcast ▸ hpow) ?_⟩
    intro e
    have := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt ht, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn.one_lt] at this
    exact ha₁ this
  · rintro ⟨⟨ha₂, han⟩, ho⟩
    have haL : (a : ZMod n) ^ L = 1 := by rw [← ho, pow_orderOf_eq_one]
    obtain ⟨j, hj, he⟩ := hB.eq_pow_of_pow_eq_one (ξ := (a : ZMod n) / (m : ZMod n))
      (by simp [div_pow, haL, hM])
    refine ⟨by omega, j, hj, ?_⟩
    have hmba : (m : ZMod n) * b ^ j = a := by rw [he, mul_div_cancel₀ _ hM₀]
    have hv := congrArg ZMod.val hmba
    have halt : a < n := by omega
    simpa only [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt halt] using hv

end MetaMathlibExt
