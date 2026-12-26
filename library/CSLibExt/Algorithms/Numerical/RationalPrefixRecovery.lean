/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Dyadic prefixes of bounded-denominator rationals

For a denominator bound `N ≥ 1`, use the least bit length `l` such that
`N ^ 2 ≤ 2 ^ l`. The integer value of the prefix determines a half-open dyadic
cell and its midpoint. Leading zeroes are recovered from `N`, so the pair
`(N, prefix)` represents the full prefix without a separate length field.
-/

@[expose] public section

namespace Cslib.Numerical.RationalPrefix

/-- The number of fractional bits used to recover a rational with denominator at most `N`. -/
def prefixBitCount (N : ℕ) : ℕ := Nat.clog 2 (N ^ 2)

/-- The prefix length is the ceiling of the base-two logarithm of the squared bound. -/
theorem prefixBitCount_eq (N : ℕ) : prefixBitCount N = Nat.clog 2 (N ^ 2) := rfl

/-- A bit length suffices exactly when its dyadic denominator is at least the squared bound. -/
theorem prefixBitCount_le_iff (N l : ℕ) : prefixBitCount N ≤ l ↔ N ^ 2 ≤ 2 ^ l := by
  rw [prefixBitCount_eq, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

/-- The denominator of the dyadic cell determined by the prefix length. -/
def dyadicScale (N : ℕ) : ℕ := 2 ^ prefixBitCount N

/-- The dyadic scale is the base-two power with exponent `prefixBitCount N`. -/
theorem dyadicScale_eq (N : ℕ) : dyadicScale N = 2 ^ prefixBitCount N := rfl

/-- The dyadic denominator is always positive. -/
theorem dyadicScale_pos (N : ℕ) : 0 < dyadicScale N := by
  rw [dyadicScale_eq]
  exact pow_pos (by decide : 0 < (2 : ℕ)) _

/-- The dyadic denominator is at least the squared bound. -/
theorem sq_le_dyadicScale (N : ℕ) : N ^ 2 ≤ dyadicScale N :=
  (prefixBitCount_le_iff N (prefixBitCount N)).mp le_rfl

/-- The integer value of the fixed-length binary prefix of `j / r` for `j < r`. -/
def prefixValue (N j r : ℕ) : ℕ := j * dyadicScale N / r

/-- The prefix value is computed by scaling and natural-number division. -/
theorem prefixValue_eq (N j r : ℕ) : prefixValue N j r = j * dyadicScale N / r := rfl

/-- For a proper fraction, the prefix value fits in the prescribed number of bits. -/
theorem prefixValue_lt_dyadicScale (N : ℕ) {j r : ℕ} (hjr : j < r) :
    prefixValue N j r < dyadicScale N := by
  rw [prefixValue_eq, Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hjr)]
  simpa only [mul_comm (dyadicScale N) r] using
    mul_lt_mul_of_pos_right hjr (dyadicScale_pos N)

/-- The half-open rational interval with left endpoint `k/q` and right endpoint `(k+1)/q`,
where `q` is the dyadic scale. -/
def prefixCell (N k : ℕ) : Set ℚ :=
  Set.Ico ((k : ℚ) / dyadicScale N) (((k : ℚ) + 1) / dyadicScale N)

/-- The left endpoint belongs to the cell and the right endpoint does not. -/
theorem mem_prefixCell (N k : ℕ) (x : ℚ) : x ∈ prefixCell N k ↔
    (k : ℚ) / dyadicScale N ≤ x ∧ x < ((k : ℚ) + 1) / dyadicScale N := Iff.rfl

/-- The exact rational midpoint of the prefix cell. -/
def prefixMidpoint (N k : ℕ) : ℚ := (2 * (k : ℚ) + 1) / (2 * dyadicScale N)

/-- The midpoint of the `k`th cell is `(2*k + 1)/(2*q)`, with `q = dyadicScale N`. -/
theorem prefixMidpoint_eq (N k : ℕ) :
    prefixMidpoint N k = (2 * (k : ℚ) + 1) / (2 * dyadicScale N) := rfl

/-- A fraction in `[0, 1)` in lowest terms, with denominator at most `N`. -/
def ReducedWithin (N j r : ℕ) : Prop := j < r ∧ r ≤ N ∧ Nat.Coprime j r

/-- The conditions for a reduced proper fraction with denominator at most `N`. -/
theorem reducedWithin_iff (N j r : ℕ) :
    ReducedWithin N j r ↔ j < r ∧ r ≤ N ∧ Nat.Coprime j r := Iff.rfl

/-- A fraction with positive denominator is in the cell exactly when its prefix has value `k`. -/
theorem mem_prefixCell_iff_prefixValue (N k : ℕ) {j r : ℕ} (hr : 0 < r) :
    (j : ℚ) / r ∈ prefixCell N k ↔ prefixValue N j r = k := by
  have hq : (0 : ℚ) < (dyadicScale N : ℚ) := by exact_mod_cast dyadicScale_pos N
  have hrq : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  rw [mem_prefixCell, div_le_div_iff₀ hq hrq, div_lt_div_iff₀ hrq hq, prefixValue_eq]
  constructor
  · rintro ⟨hl, hu⟩
    have hl' : k * r ≤ j * dyadicScale N := by exact_mod_cast hl
    have hu' : j * dyadicScale N < (k + 1) * r := by exact_mod_cast hu
    have h₁ := (Nat.le_div_iff_mul_le hr).mpr hl'
    have h₂ := (Nat.div_lt_iff_lt_mul hr).mpr hu'
    omega
  · intro h
    have hl : k * r ≤ j * dyadicScale N := (Nat.le_div_iff_mul_le hr).mp h.ge
    have hu : j * dyadicScale N < (k + 1) * r :=
      (Nat.div_lt_iff_lt_mul hr).mp (h ▸ Nat.lt_succ_self k)
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

end Cslib.Numerical.RationalPrefix
