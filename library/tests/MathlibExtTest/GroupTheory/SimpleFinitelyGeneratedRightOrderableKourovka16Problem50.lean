/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SimpleFinitelyGeneratedRightOrderableKourovka16Problem50

open MathlibExt.GroupTheory.SimpleFinitelyGeneratedRightOrderableKourovka16Problem50Wanted

/-- The same simple finitely generated witness admits a relation for which right translation
both preserves and reflects comparisons. -/
example : ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ Group.FG G ∧
    ∃ r ∈ rightOrders G, ∀ a b c : G, r (a * c) (b * c) ↔ r a b := by
  obtain ⟨G, inst, hs, hf, r, hr⟩ := existsSimpleFGRightOrderable_holds
  refine ⟨G, inst, hs, hf, r, hr, fun a b c ↦ ⟨fun h ↦ ?_, hr.2 a b c⟩⟩
  simpa using hr.2 _ _ c⁻¹ h
