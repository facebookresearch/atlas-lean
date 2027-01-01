/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scales for partitioning the primes

Take `s = b 2^j` at index `j` and set the logarithmic cutoff to `L / (64 s^4)`.
For `b > 0` and `L ≥ 128 b^4`, the cutoffs decrease by a factor of sixteen from an
initial value of at least two until a cutoff lies in `[2, 32)`. For `b > 0`, the inverse
sizes sum to at most `2 / b` on every finite set of indices.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

/-- The integer size `b 2^j` determining the threshold and the polynomial degrees. -/
def blockSize (b j : ℕ) : ℕ := b * 2 ^ j

/-- The logarithm of the upper cutoff on primes at index `j`. -/
noncomputable def level (b : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  L / (64 * (blockSize b j : ℝ) ^ 4)

variable {b : ℕ} {L : ℝ}

/-- The size at index `j` is at least the initial size, by `Nat.one_le_two_pow`. -/
theorem le_blockSize (b j : ℕ) : b ≤ blockSize b j :=
  le_mul_of_one_le_right (Nat.zero_le b) Nat.one_le_two_pow

/-- For positive initial size, the index is strictly smaller than its size,
by `Nat.lt_two_pow_self`. -/
theorem lt_blockSize (hb : 0 < b) (j : ℕ) : j < blockSize b j :=
  Nat.lt_two_pow_self.trans_le (le_mul_of_one_le_left (Nat.zero_le _) hb)

/-- A positive initial size gives positive real sizes at all indices. -/
theorem blockSize_pos (hb : 0 < b) (j : ℕ) : 0 < (blockSize b j : ℝ) :=
  Nat.cast_pos.mpr (hb.trans_le (le_blockSize b j))

/-- Every level is positive for positive `b` and `L`. -/
theorem level_pos (hb : 0 < b) (hL : 0 < L) (j : ℕ) : 0 < level b L j := by
  have := blockSize_pos hb j
  unfold level
  positivity

/-- The level at the next index is one sixteenth of the current level. -/
theorem level_succ (b : ℕ) (L : ℝ) (j : ℕ) : level b L (j + 1) = level b L j / 16 := by
  simp only [level, blockSize, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- For positive `b` and `L`, the levels are decreasing. -/
theorem level_antitone (hb : 0 < b) (hL : 0 < L) : Antitone (level b L) := by
  refine antitone_nat_of_succ_le fun j => ?_
  rw [level_succ]
  linarith [level_pos hb hL j]

/-- For positive `b` and `L`, every level is at most `L/10`. -/
theorem level_le (hb : 0 < b) (hL : 0 < L) (j : ℕ) : level b L j ≤ L / 10 := by
  have h : (1 : ℝ) ≤ blockSize b j := by exact_mod_cast hb.trans_le (le_blockSize b j)
  exact div_le_div_of_nonneg_left hL.le (by norm_num)
    (by linarith [one_le_pow₀ h (n := 4)] : (10 : ℝ) ≤ 64 * blockSize b j ^ 4)

/-- For positive `b` and `L ≥ 128 b^4`, some level lies in `[2,32)`. -/
theorem exists_last_level (hb : 0 < b) (hL : 128 * (b : ℝ) ^ 4 ≤ L) :
    ∃ J, 2 ≤ level b L J ∧ level b L J < 32 := by
  have h0 : 2 ≤ level b L 0 := by
    simp only [level, blockSize, pow_zero, mul_one]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hex : ∃ j, level b L j < 2 := by
    obtain ⟨j, hj⟩ := exists_nat_gt L
    have h : (j : ℝ) < blockSize b j := by exact_mod_cast lt_blockSize hb j
    have hp : (1 : ℝ) ≤ blockSize b j := by exact_mod_cast hb.trans_le (le_blockSize b j)
    have hs : (blockSize b j : ℝ) ≤ blockSize b j ^ 4 :=
      le_self_pow₀ hp (by decide : 4 ≠ 0)
    refine ⟨j, (div_lt_iff₀ (by positivity : (0 : ℝ) < 64 * blockSize b j ^ 4)).mpr ?_⟩
    linarith
  have hn : Nat.find hex ≠ 0 := by
    intro h
    have hx := Nat.find_spec hex
    rw [h] at hx
    exact (not_lt.mpr h0) hx
  let J := Nat.find hex - 1
  have he : J + 1 = Nat.find hex := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
  have hu : level b L (J + 1) < 2 := he.symm ▸ Nat.find_spec hex
  rw [level_succ] at hu
  exact ⟨J, le_of_not_gt (Nat.find_min hex (by omega)), by linarith⟩

/-- For positive initial size the sum of the reciprocal sizes over any finite set
of indices is at most `2 / b`, by `tsum_geometric_two`. -/
theorem sum_inv_size (hb : 0 < b) (s : Finset ℕ) :
    ∑ j ∈ s, (blockSize b j : ℝ)⁻¹ ≤ 2 / b := by
  have h := summable_geometric_two.sum_le_tsum s (fun _ _ => by positivity)
  rw [tsum_geometric_two] at h
  rw [le_div_iff₀ (by positivity), sum_mul]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun j _ => ?_
  simp only [blockSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  rw [← mul_pow]
  norm_num

end MathlibExt.NumberTheory.ShiftedZetaMoments
