/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.ChildWidths
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-!
# Sums of powers of relative cylinder widths

Interpolate between the telescoping sum at exponent one and a convergent
majorant at exponent three quarters. The interpolation is uniform over both
the parent cylinder and the number of children retained.
-/

namespace MathlibExt.NumberTheory.BoundedTernary.Cylinder

open Real Finset

/-- The ratio of the width of child `k` to the parent width. -/
@[expose] public noncomputable def ratio (M : Cylinder) (k : ℕ) :=
  (M.child k).width / M.width

private lemma decay (M : Cylinder) (k : ℕ) :
    M.ratio k ^ (3/4 : ℝ) ≤ (2 : ℝ) ^ (3/4 : ℝ) * (1 / ((k : ℝ) + 1) ^ (3/2 : ℝ)) := by
  have h : M.ratio k ≤ 2 / ((k : ℝ) + 1) ^ 2 := (div_le_iff₀ M.width_pos).mpr (M.child_decay k)
  have h₀ := div_pos (M.child k).width_pos M.width_pos
  refine (rpow_le_rpow h₀.le h (by norm_num : 0 ≤ (3/4 : ℝ))).trans_eq ?_
  rw [div_rpow (by norm_num) (by positivity), ← rpow_natCast_mul (by positivity),
    mul_one_div, show (↑(2 : ℕ) : ℝ) * (3 / 4) = 3 / 2 by norm_num]

private lemma uniform :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : Cylinder) (m : ℕ), ∑ k ∈ range m, M.ratio k ^ (3/4 : ℝ) ≤ B := by
  let f (k : ℕ) : ℝ := (2 : ℝ) ^ (3/4 : ℝ) * (1 / ((k : ℝ) + 1) ^ (3/2 : ℝ))
  have h (k) : 0 ≤ f k := by unfold f; positivity
  have hf : Summable f := by
    have h' := (summable_nat_add_iff 1).mpr
      (summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3/2 : ℝ)))
    simpa [f] using h'.mul_left ((2 : ℝ) ^ (3/4 : ℝ))
  exact ⟨∑' k, f k, tsum_nonneg h, fun M m =>
    (sum_le_sum fun k _ => M.decay k).trans (hf.sum_le_tsum _ fun k _ => h k)⟩

/-- For any `η > 0` some `1/2 < σ < 1` makes the sum of the `σ`-powers of the first
`m` child width ratios at most `1 + η` for every cylinder and every `m`. -/
public theorem exists_exponent {η : ℝ} (hη : 0 < η) :
    ∃ σ : ℝ, 1 / 2 < σ ∧ σ < 1 ∧ ∀ (M : Cylinder) (m : ℕ),
      ∑ k ∈ range m, (M.ratio k) ^ σ ≤ 1 + η := by
  obtain ⟨B, hB, hu⟩ := uniform
  let δ := min 1 (η / (B + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have h₁ : δ ≤ 1 := min_le_left _ _
  have h₂ : δ * (B + 1) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨1 - δ + 3/4 * δ, by linarith, by linarith, fun M m => ?_⟩
  have he (k : ℕ) : M.ratio k ^ (1 - δ + 3/4 * δ) ≤
      (1 - δ) * M.ratio k + δ * M.ratio k ^ (3/4 : ℝ) := by
    have h : 0 < M.ratio k := div_pos (M.child k).width_pos M.width_pos
    rw [rpow_add h, rpow_mul h.le]
    exact geom_mean_le_arith_mean2_weighted (by linarith) hδ.le h.le (by positivity) (by ring)
  have hs : ∑ k ∈ range m, M.ratio k ≤ 1 := by
    simp only [ratio, ← sum_div]
    exact (div_le_one M.width_pos).mpr (M.sum_width m)
  refine (sum_le_sum fun k _ => he k).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (hu M m) hδ.le]

end MathlibExt.NumberTheory.BoundedTernary.Cylinder
