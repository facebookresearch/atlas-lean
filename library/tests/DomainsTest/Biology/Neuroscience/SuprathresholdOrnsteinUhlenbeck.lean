/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.SuprathresholdOrnsteinUhlenbeck

/-!
# Tests for the suprathreshold Ornstein–Uhlenbeck first-passage density
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace WantedExt.Biology.SuprathresholdOrnsteinUhlenbeckWanted

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ) (hY : IsOrnsteinUhlenbeckFromZero 1 1 Y P)
    (hcont : ∀ ω, Continuous (Y · ω)) :
    ∃ ρ : ℝ → ℝ,
      HasDerivAt
        (fun s : ℝ => (P {ω | firstPassageTime 1 2 1 Y ω ≤
          (s.toNNReal : WithTop ℝ≥0)}).toReal) (ρ 2) 2 ∧
      2 * (512 / (9 * π)) * exp (-(1 + 1 / 32) * exp 12) < ρ 2 := by
  obtain ⟨ρ, hd, hl⟩ :=
    firstPassageDensity_lower_bound P 1 1 2 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) Y hY hcont
  refine ⟨ρ, hd 2 (by norm_num), ?_⟩
  have ht : log 9 / 2 < (2 : ℝ) := by
    have h : (9 : ℝ) < exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      have he : (3 : ℝ) < exp 2 := by
        have h := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
        norm_num at h
        exact h
      nlinarith
    have hl' : log 9 < (4 : ℝ) := (Real.log_lt_iff_lt_exp (by norm_num)).2 h
    linarith
  have h := hl 2 (by norm_num [max_def]; exact ht)
  norm_num at h ⊢
  exact h

end WantedExt.Biology.SuprathresholdOrnsteinUhlenbeckWanted
