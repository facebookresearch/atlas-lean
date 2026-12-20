/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

namespace MathlibExtTest.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph

open scoped LinearAlgebra.Projectivization _root_.OnePoint

-- The homeomorphism sends `t` to `[t : 1]` and `∞` to `[1 : 0]`.
example (t : ℂ) :
    OnePoint.homeomorphProjectivization ℂ t = Projectivization.mk ℂ ![t, 1] (by simp) := by
  simp

example : OnePoint.homeomorphProjectivization ℂ ∞ = Projectivization.mk ℂ ![1, 0] (by simp) := by
  simp

-- Its inverse sends `[v₀ : v₁]` to `v₀ / v₁`, or `∞` when `v₁ = 0`.
example (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    (OnePoint.homeomorphProjectivization ℂ).symm (Projectivization.mk ℂ v hv) =
      if v 1 = 0 then ∞ else ((v 1)⁻¹ * v 0 : ℂ) := by
  change (OnePoint.equivProjectivization ℂ).symm _ = _
  simp

-- The complex and real projective lines are compact Hausdorff spaces.
example : CompactSpace (ℙ ℂ (Fin 2 → ℂ)) := inferInstance
example : T2Space (ℙ ℂ (Fin 2 → ℂ)) := inferInstance
example : CompactSpace (ℙ ℝ (Fin 2 → ℝ)) := inferInstance
example : T2Space (ℙ ℝ (Fin 2 → ℝ)) := inferInstance

-- `ℙ¹(ℂ)` is the sphere `S²` and `ℙ¹(ℝ)` the circle.
example : Nonempty (ℙ ℂ (Fin 2 → ℂ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨Projectivization.complexProjectiveLineHomeomorphSphere⟩

example : Nonempty (ℙ ℝ (Fin 2 → ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨Projectivization.realProjectiveLineHomeomorphSphere⟩

-- The construction also applies to other proper fields, such as the `p`-adic numbers.
example (p : ℕ) [Fact p.Prime] : CompactSpace (ℙ ℚ_[p] (Fin 2 → ℚ_[p])) := inferInstance

end MathlibExtTest.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph
