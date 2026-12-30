/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.Iteration
import Mathlib.Tactic

/-!
# Extracting the partition progressions

At an odd step the eta quotient cancels the ordinary Euler factor
and adds a shift before extraction. At an even step the expanded
Euler factor comes out of the extraction unchanged in its original
variable. Track the shifts before reindexing the partition numbers.
-/

open MetaMathlibExt PowerSeries Finset

namespace MathlibExt.PartitionCongruences

/-- The total displacement, in the original variable, from the
leading powers in the first `k` twists. -/
@[expose] public def displacement (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => displacement p k + p ^ k * (if k % 2 = 0 then (p ^ 2 - 1) / 24 else 0)

/-- The partition series on the progression with the accumulated
displacement, assigning zero to negative indices. -/
@[expose] public noncomputable def progression (p k : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if displacement p k ≤ p ^ k * n then
      (partitionFunction (p ^ k * n - displacement p k) : ℂ) else 0

variable {p : ℕ}

/-- Under the twist conditions the shift times 24 plus one is
the power of the level at the next even exponent, counting the
exponent itself if it is even. -/
public theorem displacement_eq (h : Twist p) (k : ℕ) :
    24 * displacement p k + 1 = p ^ (k + k % 2) := by
  induction k with
  | zero => simp [displacement]
  | succ k ih =>
    rw [displacement, mul_add, add_right_comm, ih]
    split
    next hk =>
      rw [hk, add_zero, show k + 1 + (k + 1) % 2 = k + 2 by omega, pow_add]
      conv_rhs => rw [← h.degree]
      ring
    next hk =>
      rw [mul_zero, mul_zero, add_zero, show k + 1 + (k + 1) % 2 = k + k % 2 by omega]

variable [NeZero p]

/-- At a nonzero level, a series expanded by that level comes
out of the formal Hecke operator in the original variable. -/
public theorem heckeU_expand_mul (a b : ℂ⟦X⟧) :
    PowerSeries.heckeU p (expand p (NeZero.ne _) a * b) = a * PowerSeries.heckeU p b := by
  ext1 n
  rw [coeff_heckeU, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (expand p (NeZero.ne _) a) * coeff j b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i a * coeff j (PowerSeries.heckeU p b))]
  have hi : (range n.succ).image (p * ·) ⊆ range (p * n).succ := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range_succ_iff.mpr (Nat.mul_le_mul_left p (mem_range_succ_iff.mp hj))
  rw [← sum_subset hi, sum_image (mul_right_injective₀ (NeZero.ne p)).injOn]
  · simp only [coeff_expand_mul, coeff_heckeU, Nat.mul_sub_left_distrib]
  · intro i hi' hn
    have hd : ¬p ∣ i := by
      rintro ⟨j, rfl⟩
      exact hn (mem_image.mpr ⟨j, mem_range_succ_iff.mpr (Nat.le_of_mul_le_mul_left
        (mem_range_succ_iff.mp hi') (NeZero.pos p)), rfl⟩)
    rw [coeff_expand_of_not_dvd _ _ _ hd, zero_mul]

private theorem shift_step (k : ℕ) :
    PowerSeries.heckeU p
      (X ^ (if k % 2 = 0 then (p ^ 2 - 1) / 24 else 0) * progression p k) =
      progression p (k + 1) := by
  ext1 n
  rw [coeff_heckeU, coeff_X_pow_mul', progression, coeff_mk, progression, coeff_mk,
    displacement, pow_succ p k, mul_assoc (p ^ k), Nat.mul_sub_left_distrib]
  generalize (if k % 2 = 0 then (p ^ 2 - 1) / 24 else 0) = d
  split
  next h =>
    have h' := Nat.mul_le_mul_left (p ^ k) h
    rw [← Nat.sub_add_eq, add_comm (p ^ k * d)]
    split_ifs <;> first | rfl | omega
  next h =>
    have h' := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge h) (pow_pos (NeZero.pos p) k)
    rw [ite_eq_right (by omega)]

/-- For a nonzero level, after `k` steps the iterated series is
the progression series multiplied by the Euler series at even
steps and its level expansion at odd steps. -/
public theorem iterate_eq (k : ℕ) : iterateSeries p k =
    (if k % 2 = 0 then pentagonalSeries ℂ else expand p (NeZero.ne _) (pentagonalSeries ℂ)) *
      progression p k := by
  induction k with
  | zero =>
    rw [iterateSeries, ite_eq_left (by decide : 0 % 2 = 0)]
    have he : progression p 0 = (pentagonalSeries ℂ)⁻¹ := by
      simp [progression, displacement, partition_series]
    rw [he, PowerSeries.mul_inv_cancel _ (by simp [euler_lead])]
  | succ k ih =>
    have hs := shift_step (p := p) k
    rw [iterateSeries, transform, ih]
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left hk] at hs
      rw [show (k + 1) % 2 = 1 by omega, pow_one, ite_eq_left hk,
        ite_eq_right (by decide : (1 : ℕ) ≠ 0), ← hs, ← heckeU_expand_mul, etaUnit,
        show expand (p ^ 2) (NeZero.ne _) (pentagonalSeries ℂ) =
          expand p (NeZero.ne _) (expand p (NeZero.ne _) (pentagonalSeries ℂ)) by
            simp only [sq]
            exact expand_mul p (NeZero.ne _) p (NeZero.ne _) _]
      have hc := PowerSeries.inv_mul_cancel (pentagonalSeries ℂ) (by simp [euler_lead])
      rw [← mul_assoc, mul_assoc (X ^ _), mul_assoc _ _ (pentagonalSeries ℂ), hc, mul_one,
        mul_comm (X ^ _), mul_assoc]
    · rw [ite_eq_right hk, pow_zero, one_mul] at hs
      rw [show (k + 1) % 2 = 0 by omega, pow_zero, one_mul, ite_eq_right hk,
        ite_eq_left rfl, heckeU_expand_mul, hs]

end MathlibExt.PartitionCongruences
