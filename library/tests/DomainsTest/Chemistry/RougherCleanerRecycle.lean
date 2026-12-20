/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.RougherCleanerRecycle
import Mathlib.Tactic.NormNum

/-! # Regression tests for the rougher–cleaner circuit with cleaner-tail recycle -/

namespace DomainsTest.Chemistry.RougherCleanerRecycle

-- Fresh feed `10` with rougher and cleaner fractions `1/2`: gain `1/4`, so the
-- steady rougher flow is uniquely `40/3` and every steady flow yields recovery `1/3`.
example : (∃! f : ℝ, f = (10:ℝ) + (1 - 1/2) * ((1/2) * f)) ∧
    (∀ f : ℝ, f = (10:ℝ) + (1 - 1/2) * ((1/2) * f) →
      f = 40/3 ∧ (1/2) * ((1/2) * f) / 10 = 1/3) := by
  obtain ⟨_, hmain, _⟩ :=
    Domains.Chemistry.rougher_cleaner_recycle 10 (1/2) (1/2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hg : (1/2:ℝ) * (1 - 1/2) < 1 := by norm_num
  obtain ⟨_, hex, hclosed, hconc, _, _⟩ := hmain hg
  have hval : (10:ℝ) / (1 - (1/2) * (1 - 1/2)) = 40/3 := by norm_num
  have hrec : (1/2:ℝ) * (1/2) / (1 - (1/2) * (1 - 1/2)) = 1/3 := by norm_num
  refine ⟨hex, fun f hf => ?_⟩
  have hfeq : f = (10:ℝ) / (1 - (1/2) * (1 - 1/2)) := (hclosed f).mp hf
  rw [hval] at hfeq
  have hconc' := (hconc f hf).2
  rw [hrec] at hconc'
  exact ⟨hfeq, hconc'⟩

-- The same circuit in gain form: at flow `40/3` the balance reads
-- `f = f₀ + gain * f` with gain `(1/2) * (1 - 1/2)`.
example : (40/3:ℝ) = 10 + ((1/2) * (1 - 1/2)) * (40/3) := by
  obtain ⟨hform, _, _⟩ :=
    Domains.Chemistry.rougher_cleaner_recycle 10 (1/2) (1/2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hsteady : (40/3:ℝ) = 10 + (1 - 1/2) * ((1/2) * (40/3)) := by norm_num
  exact (hform (40/3)).mp hsteady

-- Full rougher pull with no cleaner recovery: gain `1`, no steady flow exists.
example : (1:ℝ) * (1 - 0) = 1 ∧ ¬ ∃ f : ℝ, f = (10:ℝ) + (1 - 0) * ((1:ℝ) * f) := by
  obtain ⟨_, _, hunitcase⟩ :=
    Domains.Chemistry.rougher_cleaner_recycle 10 1 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact hunitcase rfl rfl

end DomainsTest.Chemistry.RougherCleanerRecycle
