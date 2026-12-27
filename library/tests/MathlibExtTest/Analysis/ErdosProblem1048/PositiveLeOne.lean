/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1048.PositiveLeOne
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.NormNum

/-!
# Tests for the positive case of Erdős problem 1048
-/

namespace MathlibExtTest.Analysis.ErdosProblem1048.PositiveLeOne

open Polynomial MathlibExt.Analysis.ErdosProblem1048Wanted

-- State the strict set explicitly and retain the weak inequality on roots.
example (r : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (f : ℂ[X]) (hm : f.Monic)
    (hd : f.degree ≥ 1) (hroots : ∀ a ∈ f.roots, ‖a‖ ≤ r) :
    ∃ z ∈ {w : ℂ | ‖f.eval w‖ < 1}, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn {w : ℂ | ‖f.eval w‖ < 1} z) :=
  positiveLeOne_holds r hr₀ hr₁ f hm hd hroots

-- At r = 1 the origin can be outside the open set, even when both roots lie on the circle.
example : (0 : ℂ) ∉ openLevelSet (X ^ 2 - C 1) ∧
    ∃ z ∈ openLevelSet (X ^ 2 - C 1),
      1 < Metric.ediam (connectedComponentIn (openLevelSet (X ^ 2 - C 1)) z) := by
  let f : ℂ[X] := X ^ 2 - C 1
  have hn : 0 < (2 : ℕ) := by decide
  have hm : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have hd : f.degree ≥ 1 := by
    rw [show f.degree = ↑(2 : ℕ) from degree_X_pow_sub_C hn _]
    exact_mod_cast (show 1 ≤ (2 : ℕ) by decide)
  have hroots : ∀ a ∈ f.roots, ‖a‖ ≤ 1 := by
    intro a ha
    have he : a ^ 2 = 1 := by
      simpa [f, IsRoot, sub_eq_zero] using (mem_roots hm.ne_zero).mp ha
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [← norm_pow, he, norm_one, one_pow]
  constructor
  · simp [openLevelSet]
  · simpa only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one] using
      positiveLeOne_holds 1 zero_lt_one le_rfl f hm hd hroots

-- A repeated zero root gives a constant reflected product for every allowed radius.
example (r : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    ∃ z ∈ openLevelSet (X ^ 2), ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet (X ^ 2)) z) := by
  have hm : ((X : ℂ[X]) ^ 2).Monic := monic_X_pow 2
  have hd : ((X : ℂ[X]) ^ 2).degree ≥ 1 := by
    rw [degree_X_pow]
    exact_mod_cast (show 1 ≤ (2 : ℕ) by decide)
  refine positiveLeOne_holds r hr₀ hr₁ _ hm hd ?_
  intro a ha
  have he : a ^ 2 = 0 := by
    simpa only [IsRoot, eval_pow, eval_X] using (mem_roots hm.ne_zero).mp ha
  rw [eq_zero_of_pow_eq_zero he, norm_zero]
  exact hr₀.le

end MathlibExtTest.Analysis.ErdosProblem1048.PositiveLeOne
