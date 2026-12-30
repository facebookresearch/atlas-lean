/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PotentialTheory.SectorBoundedEnd
import Mathlib.Tactic.NormNum

/-! # Testing the two ends of a sector mode -/

open SectorMode Set

-- The second mode at opening π vanishes at r = 2, but is unbounded toward the tip.
example : ¬ ∃ M : ℝ, ∀ r ∈ Ioo (0 : ℝ) 3, |r ^ 2 - 16 * (r ^ 2)⁻¹| ≤ M := by
  rintro ⟨M, hM⟩
  have h := bounded_end_selection Real.pi_pos (by decide : 0 < (2 : ℕ))
    (by norm_num : (0 : ℝ) < 3) 1 (-16)
  rw [Nat.cast_ofNat, mul_div_assoc, div_self Real.pi_ne_zero, mul_one] at h
  have hB : (-16 : ℝ) = 0 := by
    apply h.1
    refine ⟨M, ?_⟩
    intro r hr
    rw [Real.rpow_neg hr.1.le, Real.rpow_two, one_mul, neg_mul, ← sub_eq_add_neg]
    exact hM r hr
  norm_num at hB

-- A nonzero decaying term is allowed at infinity. The square-root term must disappear.
example (A : ℝ) (h : ∃ M : ℝ, ∀ r ∈ Ioi (1 / 2 : ℝ),
    |A * Real.sqrt r + (Real.sqrt r)⁻¹| ≤ M) : A = 0 := by
  have hα : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hν : ((1 : ℕ) : ℝ) * Real.pi / (2 * Real.pi) = 1 / 2 := by
    rw [Nat.cast_one, one_mul, div_eq_div_iff hα.ne' two_ne_zero, one_mul, mul_comm]
  have hm := bounded_end_selection hα Nat.one_pos ha A 1
  rw [hν] at hm
  apply hm.2
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ?_⟩
  intro r hr
  have hr₀ : 0 < r := ha.trans hr
  rw [Real.rpow_neg hr₀.le, ← Real.sqrt_eq_rpow, one_mul]
  exact hM r hr

-- The same profile can be bounded at just one end.
example : (∀ r ∈ Ioi (1 : ℝ), |r⁻¹| ≤ 1) ∧
    ¬ ∃ M : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, |r⁻¹| ≤ M := by
  constructor
  · intro r hr
    have hr₁ : 1 < r := hr
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans hr₁))]
    exact inv_le_one_of_one_le₀ hr₁.le
  · rintro ⟨M, hM⟩
    have h := bounded_end_selection Real.pi_pos Nat.one_pos zero_lt_one 0 1
    rw [Nat.cast_one, one_mul, div_self Real.pi_ne_zero] at h
    apply (one_ne_zero : (1 : ℝ) ≠ 0)
    apply h.1
    refine ⟨M, ?_⟩
    intro r hr
    rw [zero_mul, zero_add, Real.rpow_neg_one, one_mul]
    exact hM r hr
