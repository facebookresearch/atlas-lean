/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ContinuousMaturityHematopoiesis
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Tests for the continuous-maturity model of cell differentiation

* The cytokine signal equals `1` with no mature cells, decreases on `[0, ∞)` and tends to `0`.
* With unit maturation speed, no proliferation, neutral stem-cell renewal and unit death rate,
  the constant triple `w = u = v = 1` solves the model on `[0, 1]`.
* The zero triple solves the model with zero data, whatever the rates.
-/

open Filter Topology Domains.Biology.Dynamics.ContinuousMaturityHematopoiesis

/-- With no mature cells the signal is maximal, equal to `1`. -/
example (k : ℝ) : cytokineSignal k 0 = 1 := by
  simp [cytokineSignal]

/-- For `k > 0` the signal decreases on `[0, ∞)`. -/
example {k : ℝ} (hk : 0 < k) : AntitoneOn (cytokineSignal k) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [cytokineSignal]
  have ha' : 0 < 1 + k * a := by have := Set.mem_Ici.mp ha; positivity
  exact one_div_le_one_div_of_le ha' (by nlinarith)

/-- For `k > 0` the signal tends to `0` as the number of mature cells grows. -/
example {k : ℝ} (hk : 0 < k) : Tendsto (cytokineSignal k) atTop (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => 1 + k * v) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hk)
  have hs : cytokineSignal k = (fun v : ℝ => 1 + k * v)⁻¹ := by
    funext v
    simp [cytokineSignal]
  rw [hs]
  exact h.inv_tendsto_atTop

/-- A steady state: unit maturation speed, no proliferation, neutral stem-cell renewal and unit
death rate on `[0, 1]`, with `w = u = v = 1`. -/
example : IsSolution (fun _ => 0) (fun _ _ => 1) (fun _ => 0) 1 1 1 (fun _ => 1) 1
    (fun _ => 1) (fun _ _ => 1) (fun _ => 1) where
  initial_w := rfl
  initial_u _ _ := rfl
  initial_v := rfl
  nonneg_w₀ := zero_le_one
  nonneg_u₀ _ _ := zero_le_one
  nonneg_v₀ := zero_le_one
  contDiffOn_u := contDiffOn_const
  continuousOn_w := continuousOn_const
  continuousOn_v := continuousOn_const
  stem t _ := by simpa using hasDerivAt_const t (1 : ℝ)
  mature t _ := by simpa using hasDerivAt_const t (1 : ℝ)
  transport x _ t _ := ⟨0, 0, hasDerivAt_const t (1 : ℝ), by simpa using hasDerivAt_const x (1 : ℝ),
    by simp⟩
  boundary _ _ := rfl

/-- The zero triple solves the model with zero data, whatever the rates. -/
example (α : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (μ xstar : ℝ) :
    IsSolution α g p μ xstar 0 (fun _ => 0) 0 (fun _ => 0) (fun _ _ => 0) (fun _ => 0) where
  initial_w := rfl
  initial_u _ _ := rfl
  initial_v := rfl
  nonneg_w₀ := le_rfl
  nonneg_u₀ _ _ := le_rfl
  nonneg_v₀ := le_rfl
  contDiffOn_u := contDiffOn_const
  continuousOn_w := continuousOn_const
  continuousOn_v := continuousOn_const
  stem t _ := by simpa using hasDerivAt_const t (0 : ℝ)
  mature t _ := by simpa using hasDerivAt_const t (0 : ℝ)
  transport x _ t _ := ⟨0, 0, hasDerivAt_const t (0 : ℝ), by simpa using hasDerivAt_const x (0 : ℝ),
    by simp⟩
  boundary _ _ := rfl
