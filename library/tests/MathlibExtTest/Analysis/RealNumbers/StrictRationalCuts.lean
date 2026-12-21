/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.StrictRationalCuts
import Mathlib.Analysis.Real.Sqrt

/-! # Testing strict rational cuts at rational and irrational endpoints -/

open Set Rat

namespace StrictRationalCutsTest

-- At a rational endpoint the lower cut omits the endpoint itself.
private lemma zero_cut : IsStrictLowerCut (Iio (0 : ℚ)) := by
  apply (isStrictLowerCut_iff_exists_real_endpoint _).mpr
  exact ⟨0, by ext q; simp⟩

example : ¬ (0 : ℝ) < sSup ((Rat.cast : ℚ → ℝ) '' Iio (0 : ℚ)) := by
  intro h
  have hm : (0 : ℚ) ∈ Iio (0 : ℚ) := by
    rw [zero_cut.eq_lt_sSup]
    simpa using h
  exact (lt_irrefl (0 : ℚ)) hm

example : ¬ IsStrictLowerCut (Iic (0 : ℚ)) := by
  intro hc
  obtain ⟨x, hx⟩ := (isStrictLowerCut_iff_exists_real_endpoint _).mp hc
  have h0 : (0 : ℚ) ∈ Iic (0 : ℚ) := by simp
  rw [hx] at h0
  have hxpos : (0 : ℝ) < x := by simpa using h0
  obtain ⟨q, hq, hqx⟩ := exists_rat_btwn hxpos
  have hm : q ∈ Iic (0 : ℚ) := by rw [hx]; exact hqx
  exact (show (0 : ℚ) < q by exact_mod_cast hq).not_ge hm

-- Part (a) on an irrational endpoint uses the existing supremum identity directly.
example : sSup ((Rat.cast : ℚ → ℝ) '' {q : ℚ | (q : ℝ) < Real.sqrt 2}) = Real.sqrt 2 :=
  ConditionallyCompleteLinearOrderedField.inducedMap_self _

example : (1 : ℚ) ∈ (realStrictLowerCutOrderIso (Real.sqrt 2)).val ∧
    (2 : ℚ) ∉ (realStrictLowerCutOrderIso (Real.sqrt 2)).val := by
  change (↑(1 : ℚ) : ℝ) < Real.sqrt 2 ∧ ¬ (↑(2 : ℚ) : ℝ) < Real.sqrt 2
  push_cast
  obtain hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  obtain hp := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

example : realStrictLowerCutOrderIso.symm ⟨Iio (0 : ℚ), zero_cut⟩ = 0 := by
  apply realStrictLowerCutOrderIso.injective
  rw [realStrictLowerCutOrderIso.apply_symm_apply]
  apply Subtype.ext
  ext q
  change q < 0 ↔ (q : ℝ) < 0
  exact_mod_cast Iff.rfl

end StrictRationalCutsTest
