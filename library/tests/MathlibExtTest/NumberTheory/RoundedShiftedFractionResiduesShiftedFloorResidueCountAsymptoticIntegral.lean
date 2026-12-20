/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RoundedShiftedFractionResiduesShiftedFloorResidueCountAsymptoticIntegral

/-!
# Tests for integral asymptotics of shifted floor residue counts

At shift `1 / 3`, offset `3 / 4`, and modulus `3`, the theorem gives uniform bounds for
residue one, the interior residue two, and the endpoint residue three for every `n ≥ 3`.
The tests divide the count bounds by `n` to bound the error in the residue densities.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Theorem 37 (`jis-2024-24.2.5-thm-37`).
-/

namespace MathlibExtTest.NumberTheory
namespace RoundedShiftedFractionResiduesShiftedFloorResidueCountAsymptoticIntegral

open MetaMathlibExt

private theorem density_bound (n : ℕ) (hn : 1 ≤ n) (a L C : ℝ)
    (h : |a - n * L| ≤ C * Real.sqrt n) : |a / n - L| ≤ C / Real.sqrt n := by
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnne := hnpos.ne'
  have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsne := hspos.ne'
  calc
    _ = |a - n * L|/(n : ℝ) := by
      have he : a / (n : ℝ) - L = (a - n * L) / (n : ℝ) := by field_simp
      rw [he, abs_div, abs_of_pos hnpos]
    _ ≤ (C * Real.sqrt n) / (n : ℝ) := div_le_div_of_nonneg_right h hn₀
    _ = C / Real.sqrt n := by
      field_simp
      nlinarith [congrArg (fun x : ℝ => C * x) (Real.sq_sqrt hn₀)]

example : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    |(shiftedFloorResidueCount n (1 / 3) (3 / 4) 1 3 : ℝ) / n -
      (-(1 / 3) / (1 - 1 / 3) +
        ∫ x in (0 : ℝ)..1, (1 - x) * x ^ (-(1 / 3 : ℝ)) / (1 - x ^ (3 : ℕ)))| ≤
        C / Real.sqrt n := by
  obtain ⟨C, h⟩ := (shiftedFloorResidueCount_asymptotic_integral 3 (by omega)
    (1 / 3) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨C, ?_⟩
  intro n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hbound := h n (by omega) (by nlinarith)
  have he : -(1 / 3 : ℝ) * n / (1 - 1 / 3) = (n : ℝ) * (-(1 / 3) / (1 - 1 / 3)) := by ring
  rw [he, ← mul_add] at hbound
  exact density_bound n (by omega) _ _ C hbound

example : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    |(shiftedFloorResidueCount n (1 / 3) (3 / 4) 2 3 : ℝ) / n -
      ∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((2 : ℝ) - 1 - 1 / 3) / (1 - x ^ (3 : ℕ))| ≤
        C / Real.sqrt n := by
  obtain ⟨C, h⟩ := (shiftedFloorResidueCount_asymptotic_integral 3 (by omega)
    (1 / 3) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      2 (by omega) (by omega)
  refine ⟨C, ?_⟩
  intro n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact density_bound n (by omega) _ _ C (h n (by omega) (by nlinarith))

example : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    |(shiftedFloorResidueCount n (1 / 3) (3 / 4) 3 3 : ℝ) / n -
      ∫ x in (0 : ℝ)..1, (1 - x) * x ^ ((3 : ℝ) - 1 - 1 / 3) / (1 - x ^ (3 : ℕ))| ≤
        C / Real.sqrt n := by
  obtain ⟨C, h⟩ := (shiftedFloorResidueCount_asymptotic_integral 3 (by omega)
    (1 / 3) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      3 (by omega) (by omega)
  refine ⟨C, ?_⟩
  intro n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact density_bound n (by omega) _ _ C (h n (by omega) (by nlinarith))

end RoundedShiftedFractionResiduesShiftedFloorResidueCountAsymptoticIntegral
end MathlibExtTest.NumberTheory
