/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic

/-!
# Finite convolution by integer multiplication

Encode a prefix as a natural number in base `2^32`. Multiplication
evaluates the product of the two ordinary power series modulo the
next power of the base. If the product coefficients fit in single
digits, extracting a digit therefore computes a convolution without
any carry from lower coefficients.
-/

open PowerSeries Finset

namespace MathlibExt.PartitionCongruences.Packed

/-- The base of a single digit. -/
@[expose] public def radix : ℕ := 4294967296

/-- The digit of index `i`, starting with the least significant digit. -/
@[expose] public def digit (x i : ℕ) := x / radix ^ i % radix

/-- Evaluate the first `n` terms at the radix, without reducing any term. -/
@[expose] public def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack f n + radix ^ n * f n

variable {n i x y : ℕ}

/-- Express the recursive packing as a sum by `Finset.sum_range_induction`. -/
private theorem pack_sum (f : ℕ → ℕ) (n : ℕ) :
    pack f n = ∑ k ∈ range n, radix ^ k * f k :=
  (sum_range_induction _ (pack f) rfl n fun _ _ ↦ rfl).symm

private theorem pack_digits (x n : ℕ) : pack (digit x) n = x % radix ^ n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih => rw [pack, ih, Nat.mod_pow_succ]; rfl

private theorem pack_lt {f : ℕ → ℕ} (h : ∀ i < n, f i < radix) : pack f n < radix ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have ht := ih fun i hi ↦ h i (by omega)
    rw [pack, pow_succ]
    calc
      _ < radix ^ n * (f n + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

private theorem pack_mod (f : ℕ → ℕ) (hi : i ≤ n) : pack f n ≡ pack f i [MOD radix ^ i] := by
  induction n, hi using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ n hn ih =>
    rw [pack]
    exact (ih.add ((dvd_mul_of_dvd_left (pow_dvd_pow radix hn) (f n)).modEq_zero_nat)).trans
      (by rw [add_zero])

/-- Digits below the cutoff recover the supplied values if each of
the values below the cutoff is strictly less than the radix. -/
public theorem digit_pack {f : ℕ → ℕ} (h : ∀ j < n, f j < radix) (hi : i < n) :
    digit (pack f n) i = f i := by
  have hm : pack f n % radix ^ (i + 1) = pack f (i + 1) := by
    rw [show pack f n % radix ^ (i + 1) = pack f (i + 1) % radix ^ (i + 1) from
      pack_mod f hi, Nat.mod_eq_of_lt (pack_lt fun j hj ↦ h j (by omega))]
  rw [digit, ← Nat.mod_mul_right_div_self, ← pow_succ, hm, pack,
    Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < radix) _),
    Nat.div_eq_of_lt (pack_lt fun j hj ↦ h j (by omega)), zero_add]

private noncomputable def code (f : ℕ⟦X⟧) (n : ℕ) := pack (fun i ↦ coeff i f) n

private theorem code_step (f g : ℕ⟦X⟧) (n a : ℕ) :
    code (X * f + C a * g) (n + 1) = radix * code f n + a * code g (n + 1) := by
  simp only [code, pack_sum, map_add, coeff_C_mul, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_range_succ', mul_sum]
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul,
      mul_zero, add_zero]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ', ← pow_one (X : ℕ⟦X⟧), coeff_X_pow_mul, mul_assoc]
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

private theorem code_mul (f g : ℕ⟦X⟧) (n : ℕ) :
    code (f * g) n ≡ code f n * code g n [MOD radix ^ n] := by
  induction n generalizing f with
  | zero => exact Nat.ModEq.refl 0
  | succ n ih =>
    let t := PowerSeries.mk fun i ↦ coeff (i + 1) f
    have hf : f = X * t + C (coeff 0 f) := by
      simpa only [trunc_one_left, t, pow_one, Polynomial.coe_C] using
        eq_X_pow_mul_shift_add_trunc 1 f
    have he : code f (n + 1) = radix * code t n + coeff 0 f := by
      rw [code, pack_sum, sum_range_succ', code, pack_sum, mul_sum,
        pow_zero, one_mul]
      simp only [t, coeff_mk, pow_succ', mul_assoc]
    have hm : f * g = X * (t * g) + C (coeff 0 f) * g := by
      conv_lhs => rw [hf, add_mul, mul_assoc]
    rw [hm, code_step, he, add_mul, mul_assoc, pow_succ']
    apply Nat.ModEq.add_right
    apply Nat.ModEq.mul_left'
    exact (ih t).trans ((pack_mod (fun i ↦ coeff i g) n.le_succ).symm.mul_left _)

/-- If every coefficient of the product of the two digit series below
index `n` fits in a digit, then the first `n` digits of the natural
product are those coefficients. -/
public theorem digit_mul (h : ∀ k < n,
    coeff k (PowerSeries.mk (digit x) * PowerSeries.mk (digit y)) < radix) (hi : i < n) :
    digit (x * y) i = coeff i (PowerSeries.mk (digit x) * PowerSeries.mk (digit y)) := by
  have he := code_mul (PowerSeries.mk (digit x)) (PowerSeries.mk (digit y)) n
  simp only [code, coeff_mk, pack_digits, Nat.ModEq, ← Nat.mul_mod] at he
  rw [← digit_pack h hi, digit, digit, ← Nat.mod_mul_right_div_self, ← pow_succ,
    ← Nat.mod_mul_right_div_self _ (radix ^ i) radix, ← pow_succ,
    ← Nat.mod_mod_of_dvd (x * y) (pow_dvd_pow radix hi), ← he, Nat.mod_mod_of_dvd _
      (pow_dvd_pow radix hi)]

end MathlibExt.PartitionCongruences.Packed
