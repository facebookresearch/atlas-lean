/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MaximalPeriodicSubgroupsIntegralLinear

/-!
# A finitely generated integral matrix group with no finite list of representatives
-/

open MathlibExt.GroupTheory.MaximalPeriodicSubgroupsIntegralLinearKourovka1Problem73Wanted

example : ∃ (n : ℕ) (G : Subgroup (GL (Fin n) ℤ)), G.FG ∧
    ∀ F : Set (Subgroup G), F.Finite → ∃ H : Subgroup G, IsMaximalPeriodic H ∧
      ∀ K ∈ F, ∀ g : G, ¬ (∀ x : G, x ∈ H ↔ g⁻¹ * x * g ∈ K) := by
  classical
  by_contra! h
  apply finitelyManyMaximalPeriodicClasses_refuted
  intro n G hg
  obtain ⟨F, hF, hcover⟩ := h n G hg
  exact ⟨F, hF, hcover⟩
