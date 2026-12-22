/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecificLimits.TranslatedPeaks

open Real Set Filter Topology

-- Unit height at the moving center, and half height one unit away.
example (n : ℕ) : translatedPeak n (n : ℝ) = 1 ∧ translatedPeak n ((n : ℝ) + 1) = 1/2 := by
  norm_num [translatedPeak, one_div]

example : UniformContinuous (translatedPeak 0) := (lipschitzWith_translatedPeak 0).uniformContinuous

example : (∀ n, |translatedPeak n (-1)| ≤ 1) ∧ UniformEquicontinuous translatedPeak ∧
    Tendsto (fun n => translatedPeak n (-1)) atTop (𝓝 0) := by
  obtain ⟨hb, he, hp, _⟩ := translatedPeak_arzelaAscoli_counterexample
  exact ⟨fun n => hb n (-1), he, hp (-1)⟩

-- Skipping every other index does not repair uniform convergence, for any candidate limit.
example (g : ℝ → ℝ) : ¬ TendstoUniformly (fun n : ℕ => translatedPeak (2*n)) g atTop := by
  intro h
  exact translatedPeak_arzelaAscoli_counterexample.2.2.2.1
    ⟨fun n => 2*n, g, fun i j hij => by dsimp; omega, h⟩

example : ¬ IsCompact (univ : Set ℝ) := translatedPeak_arzelaAscoli_counterexample.2.2.2.2
