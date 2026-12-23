/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.FreeGroupsCantorOrbitEquivAIMGeometricGroupTheoryProblem141

/-! # Orbits and cocycles of orbit equivalent actions of the free groups of ranks two and three -/

open MathlibExt.Dynamics.FreeGroupsCantorOrbitEquivAIMGeometricGroupTheoryProblem141Wanted

local notation "F₂" => FreeGroup (Fin 2)
local notation "F₃" => FreeGroup (Fin 3)

-- Both actions are free, and the homeomorphism maps orbits of `F₂` onto orbits of `F₃`.
example : ∃ (_ : MulAction F₂ CantorSpace) (_ : MulAction F₃ CantorSpace)
    (h : CantorSpace ≃ₜ CantorSpace), (∀ (γ : F₂) (x : CantorSpace), γ • x = x → γ = 1) ∧
      (∀ (η : F₃) (y : CantorSpace), η • y = y → η = 1) ∧
      ∀ x, h '' MulAction.orbit F₂ x = MulAction.orbit F₃ (h x) := by
  obtain ⟨_, _, _, _, _, _, hγ, hη, h, α, β, _, _, hα, hβ⟩ :=
    freeGroupsRankTwoThreeTopologicallyOrbitEquivalent_holds
  refine ⟨inferInstance, inferInstance, h, hγ, hη, fun x ↦ Set.ext fun y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨α γ x, hα γ x⟩
  · rintro ⟨η, rfl⟩
    exact ⟨β η (h x) • x, ⟨_, rfl⟩, by simpa [h.eq_symm_apply] using hβ η (h x)⟩

-- The actions are free, so at every point the cocycle `α` is a bijection from `F₂` to `F₃`.
example : ∃ (_ : MulAction F₂ CantorSpace) (_ : MulAction F₃ CantorSpace)
    (h : CantorSpace ≃ₜ CantorSpace) (α : F₂ → CantorSpace → F₃),
    (∀ γ x, α γ x • h x = h (γ • x)) ∧ ∀ x, Function.Bijective fun γ ↦ α γ x := by
  obtain ⟨_, _, _, _, _, _, hγ, hη, h, α, β, _, _, hα, hβ⟩ :=
    freeGroupsRankTwoThreeTopologicallyOrbitEquivalent_holds
  refine ⟨inferInstance, inferInstance, h, α, hα, fun x ↦ ⟨fun γ δ hγδ ↦ ?_, fun η ↦ ?_⟩⟩
  · have := h.injective ((hα γ x).symm.trans ((congrArg (· • h x) hγδ).trans (hα δ x)))
    exact (inv_mul_eq_one.1 (hγ (δ⁻¹ * γ) x (by rw [mul_smul, inv_smul_eq_iff, this]))).symm
  · have := hβ η (h x)
    rw [h.symm_apply_apply, h.eq_symm_apply, ← hα] at this
    refine ⟨β η (h x), (inv_mul_eq_one.1 (hη _ (h x) ?_)).symm⟩
    rw [mul_smul, inv_smul_eq_iff, this]
