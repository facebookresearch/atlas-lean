/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.DiffeomorphismCriticalRegularityAMR120Problem0012CircleNotSmoothableHolds

/-!
# Tests for finitely generated groups of C^(1+α) circle diffeomorphisms

The theorem is used at the exponents `1/4 < 1/2`, for the inclusion of the group, and for its
conjugates by arbitrary homeomorphisms.
-/

namespace MathlibExtTest.GroupTheory.DiffeomorphismCriticalRegularityAMR120Problem0012CircleNotSmoothableHolds

open MathlibExt.GroupTheory.DiffeomorphismCriticalRegularityAMR120Problem0012Wanted

/-- The statement at the exponents `1/4 < 1/2`. -/
example : ∃ G : Subgroup (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)), G.FG ∧
    (∀ g ∈ G, IsCircleDiffOneAlpha (1 / 4) g) ∧
    ∀ φ : G →* (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)), Function.Injective φ →
      ∃ g, ¬ IsCircleDiffOneAlpha (1 / 2) (φ g) :=
  circleNotSmoothable_holds (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- The regularity classes are strictly decreasing: the inclusion of the group is an injective
homomorphism, so some `C^{1+α}` diffeomorphism is not `C^{1+β}`. -/
example {α β : ℝ} (h₀ : 0 < α) (h₁ : α < β) (h₂ : β < 1) :
    ∃ g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
      IsCircleDiffOneAlpha α g ∧ ¬ IsCircleDiffOneAlpha β g := by
  obtain ⟨G, -, hG, h⟩ := circleNotSmoothable_holds α β h₀ h₁ h₂
  obtain ⟨g, hg⟩ := h G.subtype G.subtype_injective
  exact ⟨g, hG g g.2, hg⟩

/-- No homeomorphism of the circle conjugates the group into the `C^{1+β}` diffeomorphisms. -/
example : ∃ G : Subgroup (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)), G.FG ∧
    (∀ g ∈ G, IsCircleDiffOneAlpha (1 / 3) g) ∧
    ∀ k : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
      ∃ g ∈ G, ¬ IsCircleDiffOneAlpha (2 / 3) (k * g * k⁻¹) := by
  obtain ⟨G, hfg, hG, h⟩ := circleNotSmoothable_holds (1 / 3) (2 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨G, hfg, hG, fun k => ?_⟩
  obtain ⟨g, hg⟩ := h ((MulAut.conj k).toMonoidHom.comp G.subtype)
    ((MulAut.conj k).injective.comp G.subtype_injective)
  exact ⟨g, g.2, hg⟩

end MathlibExtTest.GroupTheory.DiffeomorphismCriticalRegularityAMR120Problem0012CircleNotSmoothableHolds
