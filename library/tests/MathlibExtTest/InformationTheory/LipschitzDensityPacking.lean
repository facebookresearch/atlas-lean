/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LipschitzDensityPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open InformationTheory MeasureTheory

private abbrev I := Set.Icc (0 : ℝ) 1

-- On [0,1], use anchor 0 and sites 1/n, …, n/n. Even arbitrary real-valued
-- centers cannot cover all the Lipschitz densities with fewer than 2^n functions.
example {n k : ℕ} (hn : 0 < n) (μ : Measure I) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : ε < (1 / (n : ℝ)) / 4) (c : Fin k → I → ℝ)
    (hcover : ∀ f : I → ℝ, LipschitzWith 1 f → (∀ x, 0 ≤ f x) →
      Integrable f μ → (∫ x, f x ∂μ) = 1 → ∃ j, ∀ x, |f x - c j x| ≤ ε) :
    2 ^ n ≤ k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let r := 1 / (n : ℝ)
  let o : I := ⟨0, by constructor <;> norm_num⟩
  let a (i : Fin n) : I :=
    ⟨((i.val : ℝ) + 1) / n, by
      constructor
      · positivity
      · apply (div_le_iff₀ hn').mpr
        rw [one_mul]
        exact_mod_cast (Nat.succ_le_of_lt i.isLt)⟩
  have hr : 0 < r := div_pos one_pos hn'
  have hr1 : r ≤ 1 := by
    apply (div_le_iff₀ hn').mpr
    rw [one_mul]
    exact_mod_cast (show 1 ≤ n by omega)
  have ho (i : Fin n) : r ≤ dist o (a i) := by
    have h : r ≤ (a i).val := by
      dsimp only [a, r]
      apply (div_le_div_iff_of_pos_right hn').mpr
      linarith only [show (0:ℝ) ≤ i.val from Nat.cast_nonneg _]
    simpa [o, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (a i).property.1] using h
  have ordered (i j : Fin n) (hij : i.val < j.val) : r ≤ dist (a i) (a j) := by
    have hsucc : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hij)
    have hd : r ≤ (a j).val - (a i).val := by
      dsimp only [r, a]
      rw [← sub_div, div_le_div_iff_of_pos_right hn']
      linarith
    simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm (a i).val (a j).val] using
      hd.trans (le_abs_self ((a j).val - (a i).val))
  have ha (i j : Fin n) (hne : i ≠ j) : r ≤ dist (a i) (a j) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ordered i j h
    · rw [dist_comm]
      exact ordered j i h
  obtain ⟨F, hF, _, hsize⟩ := lipschitz_density_packing μ a o hr hr1 ho ha
  apply hsize k ε hε c
  intro s
  rcases hF s with ⟨hl, hn0, hi, hmass⟩
  exact hcover (F s) hl hn0 hi hmass
