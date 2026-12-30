/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Union

/-! The subgroup obtained from the initial stage is proper. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example : ∃ (G : Type) (_ : Group G) (M : Subgroup G), M ≠ ⊤ ∧ ∀ x ∈ M, IsOfFinOrder x := by
  obtain ⟨a, h⟩ := initial
  obtain ⟨G, _, M, _, ⟨x, hx⟩, periodic, _⟩ := periodic_union a h
  exact ⟨G, _, M, fun eq => hx (periodic x (by rw [eq]; trivial)), periodic⟩
