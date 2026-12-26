/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.HolderSourceSet

/-!
# Tests for Hölder source sets

* Membership unfolds to the set-builder description in the definition's docstring.
* Non-vacuity: `0` lies in every Hölder source set of nonnegative radius.
* A negative radius gives the empty set.
* For the identity operator, whose kernel is trivial and for which `(T† ∘L T) ^ ν` is the
  identity, the Hölder source set of radius `E` is the closed ball of radius `E`.
-/

namespace MathlibExtTest.Analysis.InnerProductSpace.HolderSourceSet

open ContinuousLinearMap
open scoped InnerProduct

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Membership in the Hölder source set unfolds to the set-builder description in the
definition's docstring:
`x = (T^* T)^ν w` for some `w ∈ (ker T)ᗮ` with `‖w‖ ≤ E`. -/
example (T : H₁ →L[ℂ] H₂) (ν E : ℝ) (x : H₁) :
    x ∈ T.holderSourceSet ν E ↔ ∃ w ∈ T.kerᗮ, ‖w‖ ≤ E ∧ x = ((T† ∘L T) ^ ν) w := by
  simp only [holderSourceSet, Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe,
    Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨w, ⟨hw, hE⟩, rfl⟩
    exact ⟨w, hw, hE, rfl⟩
  · rintro ⟨w, hw, hE, rfl⟩
    exact ⟨w, ⟨hw, hE⟩, rfl⟩

/-- `0` lies in the Hölder source set of every order and every nonnegative radius. -/
example (T : H₁ →L[ℂ] H₂) (ν : ℝ) {E : ℝ} (hE : 0 ≤ E) : 0 ∈ T.holderSourceSet ν E :=
  ⟨0, ⟨Submodule.zero_mem _, Metric.mem_closedBall_self hE⟩, map_zero _⟩

/-- A negative radius gives the empty Hölder source set. -/
example (T : H₁ →L[ℂ] H₂) (ν : ℝ) {E : ℝ} (hE : E < 0) : T.holderSourceSet ν E = ∅ := by
  simp [holderSourceSet, Metric.closedBall_eq_empty.mpr hE]

/-- For the identity operator the Hölder source set of radius `E` is the closed ball of radius
`E`. -/
example (ν E : ℝ) : (ContinuousLinearMap.id ℂ H₁).holderSourceSet ν E = Metric.closedBall 0 E := by
  have hT : (ContinuousLinearMap.id ℂ H₁)† ∘L ContinuousLinearMap.id ℂ H₁ = 1 := by
    rw [adjoint_id, id_comp, one_def]
  rw [holderSourceSet, hT, CFC.one_rpow]
  simp [one_def]

end MathlibExtTest.Analysis.InnerProductSpace.HolderSourceSet
