/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Log

/-!
# Scaling unit fractions by a dyadic multiple of the current index

Rounding the harmonic number up allows us to work with integer cutoffs. Multiplying a
subset of the denominators in `[1,U]` by any integer above the cutoff makes its scaled
cost at most one millionth.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

variable {t u U m : ℕ}

/-- The lower cutoff for the multiplier in a correction at start `t` with residue
denominators at most `U`. -/
def cutoff (t U : ℕ) : ℕ := 1000000 * t * (⌈harmonic U⌉₊ + 1)

/-- Upper bound on the denominators obtained with a multiplier at most twice
`cutoff t U` and residue denominators at most `U`. -/
def height (t U : ℕ) : ℕ := 2 * cutoff t U * U

/-- The cutoff is at least `100t` by `Nat.le_mul_of_pos_right`. -/
lemma le_cutoff (t U : ℕ) : 100 * t ≤ cutoff t U :=
  (Nat.mul_le_mul_right t (by decide : 100 ≤ 1000000)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- For positive `U` the height is at least `100t` by `le_cutoff`. -/
lemma le_height (t : ℕ) (hU : 0 < U) : 100 * t ≤ height t U :=
  (le_cutoff t U).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_right _ hU))

/-- For `0 < u ≤ m`, take the next power of two above `m/u` using
`Nat.lt_pow_succ_log_self` and `Nat.pow_log_le_self`. Its multiple of `u` lies in `(m,2m]`. -/
lemma dyadic_multiple (hu : 0 < u) (hm : u ≤ m) :
    ∃ j : ℕ, m < 2 ^ j * u ∧ 2 ^ j * u ≤ 2 * m := by
  have h := Nat.div_pos hm hu
  refine ⟨Nat.log 2 (m / u) + 1, (Nat.div_lt_iff_lt_mul hu).mp
    (Nat.lt_pow_succ_log_self (by decide) _), ?_⟩
  rw [pow_succ', mul_assoc]
  exact Nat.mul_le_mul_left 2 ((Nat.le_div_iff_mul_le hu).mp (Nat.pow_log_le_self _ h.ne'))

/-- For a multiplier above the cutoff, any subset of `[1,U]` gives scaled cost
at most `10⁻⁶` by comparison with `harmonic_eq_sum_Icc`. -/
theorem correction_cost (hm : cutoff t U < m) {s : Finset ℕ}
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ U) :
    (t : ℚ) * (∑ n ∈ s.image (m * ·), (1 : ℚ) / n) ≤ 1 / 1000000 := by
  have hpos : 0 < m := Nat.zero_lt_of_lt hm
  have hpos' : (0 : ℚ) < m := by exact_mod_cast hpos
  have hh : ∑ d ∈ s, (d : ℚ)⁻¹ ≤ harmonic U := by
    rw [harmonic_eq_sum_Icc]
    exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_Icc.mpr (hs d hd))
      (by intros; positivity)
  have hlim : 1000000 * (t : ℚ) * (↑⌈harmonic U⌉₊ + 1) < m := by
    exact_mod_cast hm
  have hle := mul_le_mul_of_nonneg_left (hh.trans (Nat.le_ceil (harmonic U)))
    (by positivity : (0 : ℚ) ≤ 1000000 * t)
  rw [sum_image (mul_right_injective₀ hpos.ne').injOn]
  simp only [Nat.cast_mul, one_div, mul_inv_rev]
  rw [← sum_mul, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ hpos', ← one_div]
  linarith only [hle, hlim, Nat.cast_nonneg (α := ℚ) t]

/-- For any natural start and bound, `harmonic_le_one_add_log` and
`Nat.ceil_lt_add_one` bound the height by `2000000 t U (3 + log U)` including the rounding cost. -/
theorem height_le (t U : ℕ) :
    (height t U : ℝ) ≤ 2000000 * t * U * (3 + Real.log U) := by
  have hh : 0 ≤ harmonic U := by
    rw [harmonic_eq_sum_Icc]
    exact sum_nonneg fun _ _ => by positivity
  have hc : (↑⌈harmonic U⌉₊ : ℝ) < (harmonic U : ℝ) + 1 := by
    exact_mod_cast Nat.ceil_lt_add_one hh
  have hb := harmonic_le_one_add_log U
  unfold height cutoff
  push_cast
  calc
    _ = 2000000 * (t : ℝ) * U * (↑⌈harmonic U⌉₊ + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end MathlibExt.NumberTheory.EgyptianLeastStart
