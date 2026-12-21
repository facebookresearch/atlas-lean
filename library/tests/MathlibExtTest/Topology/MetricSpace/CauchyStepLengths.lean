/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.CauchyStepLengths
import Mathlib.Topology.Instances.Nat

/-! # Tests at an isolated point, at a real limit, and on an arbitrary tail -/

open Filter Topology Set Metric TopologicalSpace

namespace CauchyStepLengthsTest

-- A real sequence can return twice to the prescribed limit, then leave it again, on any tail.
example (M : ℕ) : ∃ (u : ℕ → ℝ) (n : ℕ), M ≤ n ∧ Tendsto u atTop (𝓝 3) ∧
    u n = 3 ∧ u (n + 1) = 3 ∧ u (n + 2) ≠ 3 := by
  obtain ⟨u, hu, hf⟩ := (not_isOpen_singleton_iff_exists_repeated_departures (3 : ℝ)).mp
    (not_isOpen_singleton 3)
  obtain ⟨n, hn, h₀, h₁, h₂⟩ := frequently_atTop.mp hf M
  exact ⟨u, n, hn, hu, h₀, h₁, h₂⟩

-- This construction is impossible at an isolated point.
example : ¬ ∃ u : ℕ → ℕ, Tendsto u atTop (𝓝 3) ∧
    ∃ᶠ n in atTop, u n = 3 ∧ u (n + 1) = 3 ∧ u (n + 2) ≠ 3 := fun h ↦
  (not_isOpen_singleton_iff_exists_repeated_departures (3 : ℕ)).mpr h (isOpen_discrete _)

example (u : ℕ → ℕ) (hu : CauchySeq u) :
    ∀ᶠ n in atTop, dist (u (n + 2)) (u (n + 1)) ≤ dist (u (n + 1)) (u n) :=
  discreteTopology_iff_cauchy_steps_eventually_nonincreasing.mp inferInstance u hu

example : ¬ ∀ u : ℕ → ℝ, CauchySeq u →
    ∀ᶠ n in atTop, dist (u (n + 2)) (u (n + 1)) ≤ dist (u (n + 1)) (u n) := by
  intro h
  have hd := discreteTopology_iff_cauchy_steps_eventually_nonincreasing.mpr h
  exact not_isOpen_singleton (0 : ℝ) ((discreteTopology_iff_isOpen_singleton.mp hd) 0)

-- A claimed starting index, even far out in the tail, admits a later strict increase.
example : ∃ u : ℕ → ℝ, CauchySeq u ∧ ∀ M : ℕ, ∃ n ≥ M,
    |u (n + 1) - u n| < |u (n + 2) - u (n + 1)| := by
  obtain ⟨u, hu, hn⟩ := exists_cauchySeq_not_eventually_nonincreasing_abs_sub
  refine ⟨u, hu, ?_⟩
  simpa only [not_exists, not_forall, Classical.not_imp, not_le, exists_prop] using hn

end CauchyStepLengthsTest
