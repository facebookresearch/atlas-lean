/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.EtaAverage
import Mathlib.Tactic

/-!
# Divisibility in the Fourier coefficient ring

Use rational numbers with denominator coprime to the level, viewed
inside the complex numbers. Divisibility by a power of the level
in this ring implies ordinary divisibility for natural numbers.
-/

open Finset PowerSeries

namespace MathlibExt.PartitionCongruences

/-- The fractions with integer numerator and natural denominator
coprime to the prime `p`, inside `ℂ`. -/
@[expose] public def integral (p : ℕ) [Fact p.Prime] : Subring ℂ where
  carrier := {x | ∃ d : ℕ, p.Coprime d ∧ ∃ a : ℤ, x * d = a}
  one_mem' := ⟨1, Nat.coprime_one_right _, 1, by simp⟩
  zero_mem' := ⟨1, Nat.coprime_one_right _, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨d, hd, a, ha⟩ ⟨e, he, b, hb⟩
    refine ⟨d * e, hd.mul_right he, a * e + b * d, ?_⟩
    push_cast
    linear_combination (e : ℂ) * ha + (d : ℂ) * hb
  mul_mem' := by
    rintro x y ⟨d, hd, a, ha⟩ ⟨e, he, b, hb⟩
    refine ⟨d * e, hd.mul_right he, a * b, ?_⟩
    push_cast
    rw [mul_mul_mul_comm, ha, hb]
  neg_mem' := by
    rintro x ⟨d, hd, a, ha⟩
    exact ⟨d, hd, -a, by rw [neg_mul, ha, Int.cast_neg]⟩

variable {p k l n : ℕ} {x y : ℂ}

/-- Inversion of a nonzero natural number coprime to the prime level. -/
public theorem inverse_mem [Fact p.Prime] (h : p.Coprime n) (hn : n ≠ 0) :
    (n : ℂ)⁻¹ ∈ integral p :=
  ⟨n, h, 1, by rw [inv_mul_cancel₀ (by exact_mod_cast hn), Int.cast_one]⟩

/-- At prime level the fraction `p/i` belongs to the coefficient
ring for every `1 ≤ i ≤ p`. -/
public theorem level_div_mem [Fact p.Prime] (hi : 0 < n) (hn : n ≤ p) :
    (p : ℂ) / n ∈ integral p := by
  rcases hn.eq_or_lt with rfl | hl
  · rw [div_self (by exact_mod_cast hi.ne')]
    exact one_mem _
  rw [div_eq_mul_inv]
  exact mul_mem (natCast_mem _ _) (inverse_mem
    ((Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hl)) hi.ne')

/-- Being a multiple of `p^k` over the coefficient ring at prime level. -/
@[expose] public def Multiple (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ) : Prop :=
  ∃ y ∈ integral p, x = (p : ℂ) ^ k * y

namespace Multiple

variable [Fact p.Prime]

/-- The zero coefficient is divisible at every exponent. -/
public theorem zero : Multiple p k 0 := ⟨0, zero_mem _, by simp⟩

/-- Exponent zero means membership in the coefficient ring. -/
public theorem zero_iff : Multiple p 0 x ↔ x ∈ integral p := by simp [Multiple]

/-- A lower bound on the exponent can be weakened. -/
public theorem mono (h : Multiple p k x) (hle : l ≤ k) : Multiple p l x := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨_, mul_mem (pow_mem (natCast_mem _ p) (k - l)) ha, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

/-- Any nonnegative exponent gives integrality. -/
public theorem mem (h : Multiple p k x) : x ∈ integral p :=
  zero_iff.mp (h.mono (Nat.zero_le _))

/-- Exponent bounds add under multiplication. -/
public theorem mul (h : Multiple p k x) (g : Multiple p l y) : Multiple p (k + l) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨_, mul_mem ha hb, by rw [pow_add, mul_mul_mul_comm]⟩

/-- Subtracting two multiples gives another multiple. -/
public theorem sub (h : Multiple p k x) (g : Multiple p k y) : Multiple p k (x - y) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨_, sub_mem ha hb, by rw [mul_sub]⟩

/-- Finite sums preserve a common exponent bound. -/
public theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (h : ∀ i ∈ s, Multiple p k (f i)) : Multiple p k (∑ i ∈ s, f i) := by
  unfold Multiple at h
  choose! g hg he using h
  refine ⟨∑ i ∈ s, g i, sum_mem hg, ?_⟩
  rw [mul_sum]
  exact sum_congr rfl he

/-- When `x` is integral, a divisibility bound for `p^l x` yields the
bound with `l` subtracted, truncated at zero. -/
public theorem cancel (h : x ∈ integral p) (g : Multiple p k ((p : ℂ) ^ l * x)) :
    Multiple p (k - l) x := by
  rcases le_total k l with hl | hl
  · rw [Nat.sub_eq_zero_of_le hl]
    exact zero_iff.mpr h
  obtain ⟨a, ha, he⟩ := g
  refine ⟨_, ha, mul_left_cancel₀ (pow_ne_zero l (NeZero.ne (p : ℂ))) ?_⟩
  rw [he, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hl]

/-- A natural number divisible over the coefficient ring is divisible
in `ℕ` by the same power of the level. -/
public theorem nat_dvd (h : Multiple p k n) : p ^ k ∣ n := by
  obtain ⟨y, ⟨d, hd, a, ha⟩, he⟩ := h
  apply (hd.pow_left k).dvd_of_dvd_mul_right
  rw [← Int.natCast_dvd_natCast]
  refine ⟨a, ?_⟩
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [he, mul_assoc, ha]

end Multiple

end MathlibExt.PartitionCongruences
