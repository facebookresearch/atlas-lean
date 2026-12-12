/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SupersolubleCyclicSeries
import Mathlib.Algebra.Group.PUnit

open MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted

-- The trivial group is supersoluble, through the series with no factors.
example : IsSupersoluble Unit :=
  ⟨0, fun _ => ⊤, Subgroup.eq_bot_of_subsingleton ⊤, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

-- A supersoluble group's series starts at the trivial subgroup.
example (G : Type) [Group G] (h : IsSupersoluble G) : ∃ s : ℕ → Subgroup G, s 0 = ⊥ := by
  obtain ⟨_, s, h0, -⟩ := h
  exact ⟨s, h0⟩
