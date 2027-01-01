/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PrimitiveDerangementMappingPointKourovka8Problem75
import Mathlib.Data.Fintype.Perm

/-! # Primitive groups without a derangement between two given points -/

open MathlibExt.GroupTheory.PrimitiveDerangementMappingPointKourovka8Problem75Wanted

/-- A finite primitive group in which every element mapping `α` to `β ≠ α` fixes a point. -/
example : ∃ (Ω : Type) (_ : Finite Ω) (G : Subgroup (Equiv.Perm Ω)) (α β : Ω),
    MulAction.IsPreprimitive G Ω ∧ α ≠ β ∧ ∀ g : G, g • α = β → ∃ ω : Ω, g • ω = ω := by
  by_contra h
  apply primitiveDerangementMapsPoint_refuted
  intro Ω _ G hG α β hne
  by_contra h'
  refine h ⟨Ω, inferInstance, G, α, β, hG, hne, fun g hg => ?_⟩
  by_contra h''
  exact h' ⟨g, hg, fun ω hω => h'' ⟨ω, hω⟩⟩

/-- In such a group some element does map `α` to `β`, it is not the identity, and it fixes a
point; the elements mapping `β` to `α` fix a point as well. -/
example : ∃ (Ω : Type) (_ : Finite Ω) (G : Subgroup (Equiv.Perm Ω)) (α β : Ω),
    MulAction.IsPreprimitive G Ω ∧ α ≠ β ∧
      (∃ g : G, g • α = β ∧ g ≠ 1 ∧ ∃ ω : Ω, g • ω = ω) ∧
      ∀ g : G, g • β = α → ∃ ω : Ω, g • ω = ω := by
  by_contra h
  apply primitiveDerangementMapsPoint_refuted
  intro Ω _ G hG α β hne
  by_contra h'
  have key : ∀ g : G, g • α = β → ∃ ω : Ω, g • ω = ω := by
    intro g hg
    by_contra h''
    exact h' ⟨g, hg, fun ω hω => h'' ⟨ω, hω⟩⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G α β
  refine h ⟨Ω, inferInstance, G, α, β, hG, hne, ⟨g, hg, ?_, key g hg⟩, fun k hk => ?_⟩
  · rintro rfl
    exact hne (by simpa using hg)
  · obtain ⟨ω, hω⟩ := key k⁻¹ (by rw [← hk, inv_smul_smul])
    exact ⟨ω, by rw [← hω, smul_inv_smul, hω]⟩

/-- The refuted property does hold for the symmetric group on three points. -/
example : ∀ α β : Fin 3, α ≠ β → ∃ g : Equiv.Perm (Fin 3), g α = β ∧ ∀ ω, g ω ≠ ω := by
  decide
