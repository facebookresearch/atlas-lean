/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.PackedSeries
import Mathlib.Tactic

/-!
# Changing degrees and inverting unit series

The Newton update `b ↦ b (2 - a b)` squares the error `1 - a b`.
For input of constant term one, ten updates starting at one suffice
through the largest degree used here.
-/

open PowerSeries

namespace MathlibExt.PartitionCongruences.Packed

/-- Move all coefficients up by `d` degrees and fill the lower places
with zeros, reducing and packing the first `n` terms. -/
@[expose] public def shift (p n d x : ℕ) :=
  write p n fun i ↦ if d ≤ i then digit x (i - d) else 0

/-- Pack every `d`th coefficient starting from degree zero. -/
@[expose] public def pick (p n d x : ℕ) := write p n fun i ↦ digit x (d * i)

/-- Place the old coefficients at multiples of `d` for `d > 0`. -/
@[expose] public def dilate (p n d x : ℕ) :=
  write p n fun i ↦ if d ∣ i then digit x (i / d) else 0

/-- Newton inversion for a series of constant term one, at fixed
precision `n` and with the given number of iterations. -/
@[expose] public def invert (p n x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let y := invert p n x k
    times p n y (minus p n (plus p n 1 1) (times p n x y))

namespace Jet

variable {p : ℕ} [Fact p.Prime] {n m x d : ℕ} {a b : ℂ⟦X⟧}

/-- If series differ by a prime square times a series integral at the
prime, they have the same valid digit certificates. -/
public theorem congr (h : Jet p n x a) {u : ℂ⟦X⟧} (hu : u ∈ seriesOver (integral p))
    (he : b - a = (p : ℂ⟦X⟧) ^ 2 * u) : Jet p n x b := by
  intro i hi
  obtain ⟨hl, v, hv, he'⟩ := h i hi
  have hx := congrArg (coeff i) he
  rw [map_sub, ← map_natCast (PowerSeries.C (R := ℂ)), ← map_pow, coeff_C_mul] at hx
  refine ⟨hl, coeff i u + v, add_mem (mem_seriesOver.mp hu _) hv, ?_⟩
  linear_combination hx + he'

/-- For any prime, dropping `d` low digits removes a factor `X^d`
provided the requested prefix still fits. -/
public theorem drop (h : Jet p n x (X ^ d * a)) (hm : d + m ≤ n) :
    Jet p m (x / radix ^ d) a := by
  intro i hi
  have he := h (d + i) (by omega)
  rw [coeff_X_pow_mul', ite_eq_left (Nat.le_add_right d i), Nat.add_sub_cancel_left,
    digit, pow_add, ← Nat.div_div_eq_div_mul] at he
  exact he

variable [Fact (p ≤ 11)]

/-- Moving digits up represents multiplication by `X^d` for primes
through eleven. -/
public theorem up (d : ℕ) (h : Jet p n x a) : Jet p n (shift p n d x) (X ^ d * a) := by
  refine of_write fun i hi ↦ ?_
  rw [coeff_X_pow_mul']
  split
  · exact (h _ (by omega)).2
  · simpa using Residue.cast (p := p) 0

/-- Retaining every `d`th coefficient represents extraction at a prime
through eleven if all sampled indices belong to the input prefix. -/
public theorem sample (d : ℕ) (h : Jet p n x a) (hm : ∀ i < m, d * i < n) :
    Jet p m (pick p m d x) (PowerSeries.heckeU d a) := by
  refine of_write fun i hi ↦ ?_
  rw [coeff_heckeU]
  exact (h _ (hm _ hi)).2

/-- Dilation represents expansion by a nonzero factor for primes
through eleven. -/
public theorem expand (hd : d ≠ 0) (h : Jet p n x a) :
    Jet p n (dilate p n d x) (PowerSeries.expand d hd a) := by
  refine of_write fun i hi ↦ ?_
  rw [coeff_expand]
  split
  · exact (h _ (lt_of_le_of_lt (Nat.div_le_self _ _) hi)).2
  · simpa using Residue.cast (p := p) 0

private theorem newton (h : Jet p n x a) (hn : n ≤ 650) (ha : constantCoeff a = 1) (k : ℕ) :
    ∃ b, Jet p n (invert p n x k) b ∧ X ^ (2 ^ k) ∣ 1 - a * b := by
  induction k with
  | zero =>
    refine ⟨1, one, ?_⟩
    rw [pow_zero, pow_one, X_dvd_iff]
    simp [ha]
  | succ k ih =>
    obtain ⟨b, hb, he⟩ := ih
    refine ⟨_, hb.mul ((one.add one).sub (h.mul hb hn)) hn, ?_⟩
    rw [pow_succ, pow_mul, show 1 - a * (b * (1 + 1 - a * b)) = (1 - a * b) ^ 2 by ring]
    exact pow_dvd_pow_of_dvd he _

/-- At primes through eleven, ten Newton steps give the reciprocal
of a series with constant term one to any prefix length at most 650. -/
public theorem inv (h : Jet p n x a) (hn : n ≤ 650) (ha : constantCoeff a = 1) :
    Jet p n (invert p n x 10) a⁻¹ := by
  obtain ⟨b, hb, he⟩ := h.newton hn ha 10
  refine hb.replace ?_
  have hd := dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow X
    (show n ≤ 2 ^ 10 by omega)) he) (-a⁻¹)
  rw [show (1 - a * b) * -a⁻¹ = b - a⁻¹ by
    rw [mul_neg, sub_mul, one_mul, mul_right_comm a b, PowerSeries.mul_inv_cancel _
      (by simp [ha]), one_mul, neg_sub]] at hd
  exact hd

end Jet

end MathlibExt.PartitionCongruences.Packed
