/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.CesaroCubeSpikes

open RealSeries Filter Finset Topology
open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator

private lemma spikes : cubeSpike 7 = 0 ∧ cubeSpike 8 = 2 ∧ cubeSpike 9 = 0 := by
  have h₇ : Nat.nthRoot 3 7 = 1 := Nat.nthRoot_eq_of_le_of_lt (by decide) (by decide)
  have h₈ : Nat.nthRoot 3 8 = 2 := Nat.nthRoot_eq_of_le_of_lt (by decide) (by decide)
  have h₉ : Nat.nthRoot 3 9 = 2 := Nat.nthRoot_eq_of_le_of_lt (by decide) (by decide)
  norm_num [cubeSpike, h₇, h₈, h₉]

example : cubeSpikeTerm 7 = 2 ∧ cubeSpikeTerm 8 = -2 := by
  change cubeSpike 8 - cubeSpike 7 = 2 ∧ cubeSpike 9 - cubeSpike 8 = -2
  norm_num [spikes.1, spikes.2.1, spikes.2.2]

example : (∑ k ∈ range 8, cubeSpikeTerm k) = 2 ∧ (∑ k ∈ range 9, cubeSpikeTerm k) = 0 := by
  simp only [sum_range_cubeSpikeTerm, spikes.2.1, spikes.2.2, and_self]

example : ¬ (∀ j, cubeSpikeTerm j ≤ 100) := by
  intro h
  exact cubeSpikeTerm_divergent_cesaro_zero.1 ⟨100, by rintro _ ⟨j, rfl⟩; exact h j⟩

example : ¬ Tendsto (fun N => ∑ k ∈ range N, cubeSpikeTerm k) atTop (𝓝 0) :=
  fun h => cubeSpikeTerm_divergent_cesaro_zero.2.2.1 ⟨0, h⟩

example : ∀ᶠ N : ℕ in atTop, cesaroMean (fun j => ∑ k ∈ range (j + 1), cubeSpikeTerm k) N < 1/10 :=
  cubeSpikeTerm_divergent_cesaro_zero.2.2.2.eventually_lt_const (by norm_num)
