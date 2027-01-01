/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.PackedResidues
import Mathlib.Tactic

/-!
# Truncated series modulo a prime square

A single natural number holds all coefficients below a given
cutoff, with one digit for each representative. Up to length 650
and primes through eleven, the unreduced convolution fits into
the digits of the natural product.
-/

open PowerSeries Finset

namespace MathlibExt.PartitionCongruences.Packed

/-- Each of the first `n` digits of `x` is a representative below
`p²` of the corresponding coefficient of `a` at the prime `p`. -/
@[expose] public def Jet (p : ℕ) [Fact p.Prime] (n x : ℕ) (a : ℂ⟦X⟧) : Prop :=
  ∀ i < n, digit x i < p ^ 2 ∧ Residue p (digit x i) (coeff i a)

/-- Reduce the first `n` entries modulo `p²` and pack them. -/
@[expose] public def write (p n : ℕ) (f : ℕ → ℕ) :=
  pack (fun i ↦ f i % (p ^ 2)) n

/-- Digitwise sum, reduced modulo `p²`. -/
@[expose] public def plus (p n x y : ℕ) := write p n fun i ↦ digit x i + digit y i

/-- Digitwise difference, reduced modulo `p²` for positive `p`. -/
@[expose] public def minus (p n x y : ℕ) :=
  write p n fun i ↦ digit x i + (p ^ 2 - 1) * digit y i

/-- Multiply each digit by `r` and reduce modulo `p²`. -/
@[expose] public def scale (p n r x : ℕ) := write p n fun i ↦ r * digit x i

/-- Reduce the first `n` digits of the ordinary integer product modulo `p²`. -/
@[expose] public def times (p n x y : ℕ) := write p n (digit (x * y))

/-- Repeated truncated multiplication starting at one. -/
@[expose] public def power (p n x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => times p n (power p n x k) x

namespace Jet

variable {p : ℕ} [Fact p.Prime] {n m x y : ℕ} {a b : ℂ⟦X⟧}

/-- Decrease the number of certified digits. -/
public theorem shorten (h : Jet p n x a) (hm : m ≤ n) : Jet p m x a :=
  fun i hi ↦ h i (hi.trans_le hm)

/-- Changing the series by a multiple of `X^n` does not affect the first
`n` digit certificates. -/
public theorem replace (h : Jet p n x a) (he : X ^ n ∣ a - b) : Jet p n x b := by
  intro i hi
  have hc := X_pow_dvd_iff.mp he i hi
  rw [map_sub, sub_eq_zero] at hc
  rw [← hc]
  exact h i hi

/-- The zero code represents the zero series at every prime. -/
public theorem zero : Jet p n 0 0 := by
  intro i _
  simp only [digit, Nat.zero_div, Nat.zero_mod, map_zero]
  exact ⟨pow_pos (NeZero.pos p) _, by simpa using Residue.cast (p := p) 0⟩

/-- The code one represents the unit series at every prime. -/
public theorem one : Jet p n 1 1 := by
  intro i _
  have hp := one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt (by decide : 2 ≠ 0)
  by_cases hi : i = 0
  · simp only [hi, digit, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by decide : 1 < radix),
      coeff_one, ↓reduceIte]
    exact ⟨hp, by simpa using Residue.cast (p := p) 1⟩
  have he : 1 < radix ^ i := one_lt_pow₀ (by decide : 1 < radix) hi
  simp only [digit, Nat.div_eq_of_lt he, Nat.zero_mod, coeff_one, hi, ↓reduceIte]
  exact ⟨by omega, by simpa using Residue.cast (p := p) 0⟩

variable [Fact (p ≤ 11)]

omit [Fact p.Prime] in
/-- The modulus bound from `Nat.pow_le_pow_left` for levels at most eleven. -/
private theorem bound : p ^ 2 ≤ 121 := Nat.pow_le_pow_left (Fact.out (p := p ≤ 11)) 2

/-- For a prime through eleven, reducing and packing any representatives
of the coefficients through degree `n-1` produces a valid code. -/
public theorem of_write {u : ℕ → ℕ} (h : ∀ i < n, Residue p (u i) (coeff i a)) :
    Jet p n (write p n u) a := by
  intro i hi
  have he (j : ℕ) : u j % p ^ 2 < p ^ 2 := Nat.mod_lt _ (pow_pos (NeZero.pos p) _)
  rw [write, digit_pack (fun j _ ↦ (he j).trans_le (bound.trans (by decide : 121 ≤ radix))) hi]
  exact ⟨he i, (h i hi).reduce⟩

/-- Addition of two prefix certificates at a prime through eleven. -/
public theorem add (h : Jet p n x a) (g : Jet p n y b) : Jet p n (plus p n x y) (a + b) := by
  refine of_write fun i hi ↦ ?_
  rw [map_add]
  exact (h i hi).2.add (g i hi).2

/-- Subtraction of two prefix certificates at a prime through eleven. -/
public theorem sub (h : Jet p n x a) (g : Jet p n y b) : Jet p n (minus p n x y) (a - b) := by
  refine of_write fun i hi ↦ ?_
  rw [map_sub, sub_eq_add_neg]
  exact (h i hi).2.add (g i hi).2.neg

/-- Natural scalar multiplication of a series at a prime through eleven. -/
public theorem smul (r : ℕ) (h : Jet p n x a) : Jet p n (scale p n r x) (r * a) := by
  refine of_write fun i hi ↦ ?_
  rw [← map_natCast (PowerSeries.C (R := ℂ)), coeff_C_mul]
  exact (Residue.cast r).mul (h i hi).2

/-- Multiplication of two prefixes of length at most 650 at a prime
through eleven, by a single natural multiplication and digit reductions. -/
public theorem mul (h : Jet p n x a) (g : Jet p n y b) (hn : n ≤ 650) :
    Jet p n (times p n x y) (a * b) := by
  have hc (k : ℕ) (hk : k < n) :
      coeff k (PowerSeries.mk (digit x) * PowerSeries.mk (digit y)) < radix := by
    rw [coeff_mul]
    calc
      _ ≤ ∑ _ ∈ antidiagonal k, 121 * 121 := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [coeff_mk, coeff_mk]
        have := mem_antidiagonal.mp hi
        exact Nat.mul_le_mul ((h _ (by omega : i.1 < n)).1.le.trans bound)
          ((g _ (by omega : i.2 < n)).1.le.trans bound)
      _ = (k + 1) * (121 * 121) := by simp
      _ < _ := by unfold radix; omega
  refine of_write fun i hi ↦ ?_
  rw [digit_mul hc hi, coeff_mul, coeff_mul]
  refine Residue.sum fun j hj ↦ ?_
  have := mem_antidiagonal.mp hj
  rw [coeff_mk, coeff_mk]
  exact (h j.1 (by omega)).2.mul (g j.2 (by omega)).2

/-- Powers of prefixes of length at most 650 at a prime through eleven. -/
public theorem pow (h : Jet p n x a) (k : ℕ) (hn : n ≤ 650) :
    Jet p n (power p n x k) (a ^ k) := by
  induction k with
  | zero => rw [power, pow_zero]; exact one
  | succ k ih => rw [power, pow_succ]; exact ih.mul h hn

end Jet

end MathlibExt.PartitionCongruences.Packed
