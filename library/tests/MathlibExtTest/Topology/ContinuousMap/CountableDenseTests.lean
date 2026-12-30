/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.CountableDenseTests

/-! Uniform approximation on a closed interval and the empty domain. -/

/-- One countable family works for all functions on the unit interval and all tolerances. -/
example : ∃ D : Set C(Set.Icc (0 : ℝ) 1, ℝ), D.Countable ∧
    ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ ε : ℝ, 0 < ε → ∃ g ∈ D, (⨆ x, |f x - g x|) < ε := by
  obtain ⟨D, hc, _, hD⟩ := (DenseTests.tests (Set.Icc (0 : ℝ) 1)).2.1
  refine ⟨D, hc, fun f ε hε ↦ ?_⟩
  obtain ⟨g, hg, he, hlt⟩ := hD f ε hε
  exact ⟨g, hg, he ▸ hlt⟩

/-- On the empty subset of the real line even the constant one function has norm zero. -/
example : ‖(1 : C((∅ : Set ℝ), ℝ))‖ = 0 :=
  (DenseTests.tests (∅ : Set ℝ)).2.2 inferInstance 1
