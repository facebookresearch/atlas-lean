/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LcmDenseSetsUniformHarmonicBoundOfDefect
import Mathlib.Tactic.NormNum

open Filter MetaMathlibExt

private lemma pair_cutoff {x : ℝ} (hx : 2 ≤ x) :
    naturalsInSetUpTo ({1, 2} : Set ℕ) x = {1, 2} := by
  classical
  have hx' : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  ext n
  simp only [naturalsInSetUpTo, Finset.mem_filter, Finset.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact And.right
  · rintro (rfl | rfl)
    · exact ⟨⟨by decide, by omega⟩, Or.inl rfl⟩
    · exact ⟨⟨by decide, hx'⟩, Or.inr rfl⟩

-- At C₀ = 1/3 the two-element set attains the defect threshold.
example :
    ∃ e : ℝ → ℝ, Tendsto e atTop (nhds 0) ∧
      ∀ᶠ x in atTop,
        e x < 1 / 6 ∧
        (3 / 2 : ℝ) ≤ Real.exp (((1 / 3 : ℝ) + e x) *
          truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x) ∧
        0 ≤ Real.exp (((1 / 3 : ℝ) + e x) *
          truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x) := by
  obtain ⟨e, he, hb⟩ := uniform_harmonic_bound_of_defect (1 / 3) (by norm_num)
  refine ⟨e, he, ?_⟩
  have he' : ∀ᶠ x in atTop, e x < 1 / 6 := (tendsto_order.1 he).2 _ (by norm_num)
  filter_upwards [he', hb, eventually_ge_atTop (2 : ℝ)] with x herror hbound hx
  have hS : recipSumUpTo ({1, 2} : Set ℕ) x = 3 / 2 := by
    norm_num [recipSumUpTo, pair_cutoff hx, Finset.sum_insert]
  have hG : gcdLogarithmicMoment ({1, 2} : Set ℕ) x = 5 / 2 := by
    norm_num [gcdLogarithmicMoment, pair_cutoff hx, Finset.sum_insert]
  have hD : lcmDefect ({1, 2} : Set ℕ) x = (1 / 3 : ℝ) ^ 2 := by
    norm_num [lcmDefect, hS, hG]
  exact ⟨herror, hS ▸ hbound _ hD.le, by simpa using hbound ∅ (by simp; norm_num)⟩
