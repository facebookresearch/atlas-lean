/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.Gleason.Finite
import MathlibExt.Analysis.InnerProductSpace.Gleason.Separable

/-! # Tests for Gleason's theorem on `ℂ³` -/

set_option linter.privateModule false

namespace MathlibExtTest.Gleason

open MathlibExt.Analysis.GleasonWanted.Analysis MathlibExt.Analysis.Gleason
open scoped ComplexOrder

-- The finite-dimensional theorem applies to `ℂ³`.
example (f : FrameFunction (EuclideanSpace ℂ (Fin 3))) :
    ∃! ρ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      ρ.IsPositive ∧ reTr ρ = 1 ∧ ∀ P, IsOrthProj P → f.μ P = reTr (ρ * P) :=
  gleason_theorem_finite (by simp) f

-- The frame function `P ↦ Re tr P / 3` on `ℂ³`, given by the maximally mixed state.
private noncomputable def uniform : FrameFunction (EuclideanSpace ℂ (Fin 3)) where
  μ P := reTr P / 3
  nonneg P hP := by
    have hpos : P.IsPositive := by
      rw [← ContinuousLinearMap.nonneg_iff_isPositive]
      exact ((isOrthProj_iff_isStarProjection).mp hP).nonneg
    exact div_nonneg (RCLike.nonneg_iff.mp (LinearMap.IsPositive.trace_nonneg hpos.toLinearMap)).1
      (by norm_num)
  additive P Q _ _ _ := by simp [reTr, add_div]
  normalized := by simp [reTr]

-- Gleason's theorem gives it a unique density operator, and that operator is `(1/3) • 1`.
example (ρ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
    (hρ : ρ.IsPositive ∧ reTr ρ = 1 ∧ ∀ P, IsOrthProj P → uniform.μ P = reTr (ρ * P)) :
    ρ = (3⁻¹ : ℂ) • 1 := by
  refine (gleason_theorem_finite (by simp) uniform).unique hρ ⟨?_, ?_, fun P _ => ?_⟩
  · rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    exact smul_nonneg (by rw [Complex.nonneg_iff]; norm_num) zero_le_one
  · simp [reTr]
  · simp [uniform, reTr]
    ring

-- The separable theorem applies to `ℂ³`, where the rank hypothesis is `3 ≤ 3`.
example (f : SphereFrameFunction (EuclideanSpace ℂ (Fin 3))) :
    ∃ ρ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      ρ.IsPositive ∧ ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 3)) 1,
        f.f x = (inner ℂ (x : EuclideanSpace ℂ (Fin 3)) (ρ x)).re :=
  gleason_theorem_separable (by rw [← Module.finrank_eq_rank]; simp) f

end MathlibExtTest.Gleason
