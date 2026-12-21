/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterLimits

/-!
# Tests for Hofstadter limits

The binary alphabet tests both letter frequencies and positive iterates. The one-letter
alphabet checks the boundary case, including the zeroth iterate.
-/

open Filter Topology MetaMathlibExt

example {α β : ℝ} (hα : 0 < α ∧ α ^ 2 + α - 1 = 0)
    (hβ : 0 < β ∧ β ^ 2 - β - 1 = 0) :
    Tendsto (fun n : ℕ => ((hofstadterF 2)^[3] n : ℝ) / n) atTop (𝓝 (α ^ 3)) ∧
      Tendsto (fun n : ℕ => ((hofL 2)^[3] n : ℝ) / n) atTop (𝓝 (β ^ 3)) ∧
      Tendsto (fun n : ℕ => (hofCount 2 (· = 1) n : ℝ) / n) atTop (𝓝 (α ^ 2)) ∧
      Tendsto (fun n : ℕ => (hofCount 2 (· = 2) n : ℝ) / n) atTop (𝓝 α) ∧
      α = β - 1 := by
  have h := hofstadter_limits (by decide : 1 ≤ 2) 3 hα
    (by simpa only [Nat.reduceSub, pow_one] using hβ)
  exact ⟨h.1, h.2.1, by simpa using h.2.2.1 1 (by decide) (by decide),
    by simpa using h.2.2.2.1, by simpa using h.2.2.2.2⟩

example :
    Tendsto (fun n : ℕ => ((hofstadterF 1)^[0] n : ℝ) / n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => ((hofL 1)^[2] n : ℝ) / n) atTop (𝓝 4) ∧
      Tendsto (fun n : ℕ => (hofCount 1 (· = 1) n : ℝ) / n) atTop (𝓝 1) ∧
      (1 : ℝ) = 2 - 1 := by
  have hzero := hofstadter_limits (k := 1) le_rfl 0
    (α := (1 / 2 : ℝ)) (β := 2) (by norm_num) (by norm_num)
  have htwo := hofstadter_limits (k := 1) le_rfl 2
    (α := (1 / 2 : ℝ)) (β := 2) (by norm_num) (by norm_num)
  exact ⟨by simpa using hzero.1, by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using htwo.2.1,
    by simpa using htwo.2.2.2.1, by simpa using htwo.2.2.2.2⟩
