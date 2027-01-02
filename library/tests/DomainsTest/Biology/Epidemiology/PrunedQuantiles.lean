/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PrunedQuantiles

open MeasureTheory Filter Topology Pruned Pruned.Horizon
open scoped NNReal ENNReal unitInterval

-- A successful grandchild decision cannot undo the loss of the parent.
example : [0, 0] ∉ through (lineBirth ()) 2 {[0, 0]} := by
  intro h
  have := (h [0] (by simp) (by simp)).2
  simp at this

-- A value always equal to infinity has no finite quantile at a positive level.
example {p : ℝ≥0∞} (hp : 0 < p) : quantile (fun x => if x = ∞ then 1 else 0) p = ∞ := by
  apply top_unique
  refine le_sInf fun x hx => ?_
  by_cases h : x = ∞
  · exact h.ge
  · simp [h, hp.not_ge] at hx

-- At the very atom where approximation from below fails, approximation from above
-- still converges to zero, for arbitrary time-dependent schedules.
example : ∃ r : I, ∀ a : ℕ → ℝ≥0 → I, TendstoUniformly a (fun _ => r) atTop →
    (∀ n s, r ≤ a n s) → Tendsto (fun n => quantile
      (distribution (Measure.dirac ()) lineBirth 1 childIndicator (a n)) (1 / 2)) atTop (𝓝 0) := by
  obtain ⟨conv, fin, mono, _, meas, _, r, _, _, _, hq, _⟩ := quantileConvergence
  refine ⟨r, fun a ha hle => ?_⟩
  have h := conv (Measure.dirac ()) lineBirth 1 childIndicator
    (ae_of_all _ fun _ => fin 1) mono a (fun _ => r) ha
    (fun n => (meas _).aemeasurable) (meas _).aemeasurable (1 / 2)
    ⟨ENNReal.div_pos one_ne_zero (by simp), by norm_num⟩ (by rw [hq]; simp) (.inl hle)
  simpa only [hq] using h
