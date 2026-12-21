/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.BalogSzemerediGowersExtraction

/-!
# Balog–Szemerédi–Gowers theorem

A finite set of integer vectors with large additive energy contains a large subset
with a small difference set. The proof applies
`Finset.exists_subset_card_sub_le_of_le_addEnergy`, which counts popular sums and then popular
differences.
-/

open Finset
open scoped Pointwise

namespace MathlibExt.Combinatorics.Additive.FreimanBSGWanted

/-- **Balog–Szemerédi–Gowers theorem.** Let `A ⊆ ℤⁿ` have `m` elements and additive energy
`E(A) ≥ c₀ m³` with `c₀ > 0`. Then some `A'' ⊆ A` has `|A''| ≥ 2^{-20} c₀^{12} m` and
`|A'' - A''| ≤ 2^{38} c₀^{-24} m`: Proposition 7.3 of Gowers [G01], with these explicit
constants. Gowers writes the hypothesis as `‖A * A‖₂² = #{(a, b, c, d) ∈ A⁴ : a - b = c - d}`,
which is Mathlib's `Finset.addEnergy A A` (it counts the quadruples `((a₁, a₂), (b₁, b₂))` with
`a₁ + b₁ = a₂ + b₂`, a relabelling of `a - b = c - d`). Balog and Szemerédi proved the
qualitative version with the regularity lemma; the polynomial bounds are Gowers's. -/
public theorem balog_szemeredi_gowers (n : ℕ) (A : Finset (Fin n → ℤ)) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hE : c₀ * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ A'' ⊆ A, (2 : ℝ)⁻¹ ^ 20 * c₀ ^ 12 * A.card ≤ A''.card ∧
      ((A'' - A'').card : ℝ) ≤ 2 ^ 38 * c₀⁻¹ ^ 24 * A.card := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, by simp, by simp, by simp⟩
  let d := c₀ / 2
  have hd : 0 < d := half_pos hc₀
  have hc : c₀ = 2 * d := by dsimp [d]; ring
  obtain ⟨hd1, U, hUA, hsize, hdiff⟩ :=
    exists_subset_card_sub_le_of_le_addEnergy hd hA (by rwa [← hc])
  refine ⟨U, hUA, le_trans ?_ hsize, hdiff.trans ?_⟩
  · have hp : d ^ 12 ≤ d ^ 1 := pow_le_pow_of_le_one hd.le hd1 (by decide)
    rw [hc, mul_pow]
    norm_num at hp ⊢
    linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) A.card),
      mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) A.card)]
  · have hp : d ^ 24 ≤ d ^ 9 := pow_le_pow_of_le_one hd.le hd1 (by decide)
    have hi : (d⁻¹) ^ 9 ≤ (d⁻¹) ^ 24 := by
      simpa only [inv_pow] using inv_anti₀ (pow_pos hd 24) hp
    calc
      1024 * A.card / d ^ 9 = 1024 * d⁻¹ ^ 9 * A.card := by rw [div_eq_mul_inv, inv_pow]; ring
      _ ≤ 16384 * d⁻¹ ^ 24 * A.card := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (by norm_num1) hi (by positivity) (by norm_num1)) (Nat.cast_nonneg _)
      _ = _ := by rw [hc, mul_inv_rev, mul_pow]; ring

end MathlibExt.Combinatorics.Additive.FreimanBSGWanted
