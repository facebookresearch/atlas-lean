/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import MathlibExt.Geometry.Manifold.Algebra.LieGroupCovering

@[expose] public section

open scoped ContDiff Manifold

namespace MathlibExtTest.Geometry.Manifold.Algebra.LieGroupCovering

section Topological

variable {M G : Type*} [TopologicalSpace M] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] {π : M → G} (hπ : IsCoveringMap π)
  (e₀ : M) (he₀ : π e₀ = 1)

-- `π` is a homomorphism for the covering group; it also respects quotients.
example (x y : M) : letI := hπ.coveringGroup e₀ he₀; π (x * y⁻¹) = π x * (π y)⁻¹ := by
  let := hπ.coveringGroup e₀ he₀
  have h := map_mul (hπ.coveringMonoidHom e₀ he₀) x y⁻¹
  rw [map_inv] at h
  simpa using h

-- The derived group laws hold for the lifted operations, e.g. `e₀` is also a right identity.
example (x : M) : hπ.liftMul e₀ he₀ (x, e₀) = x := by
  let := hπ.coveringGroup e₀ he₀
  exact mul_one x

-- The covering group is a topological group.
example : letI := hπ.coveringGroup e₀ he₀; IsTopologicalGroup M :=
  hπ.isTopologicalGroup_coveringGroup he₀

-- If `M` already is a topological group and `π` a covering homomorphism, the construction
-- with `e₀ = 1` recovers the given group structure.
example [inst : Group M] [IsTopologicalGroup M] (f : M →* G) (hf : IsCoveringMap f) :
    hf.coveringGroup 1 f.map_one = inst :=
  (hf.coveringGroup_unique f.map_one inst rfl (map_mul f)).symm

-- A concrete covering: the exponential `ℝ → 𝕊¹`, `t ↦ exp (i t)`, with `e₀ = 0`. The lifted
-- multiplication is addition.
example (x y : ℝ) : Circle.isCoveringMap_exp.liftMul 0 Circle.exp_zero (x, y) = x + y := by
  have := Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun p : ℝ × ℝ ↦ Circle.isCoveringMap_exp.liftMul 0 Circle.exp_zero p)
    (g₂ := fun p : ℝ × ℝ ↦ p.1 + p.2) (by fun_prop) (by fun_prop)
    (funext fun p ↦ by simp [IsCoveringMap.map_liftMul, Circle.exp_add]) (0, 0)
    (by simp [IsCoveringMap.liftMul_self])
  exact congrFun this (x, y)

-- With this structure, `ℝ` is a topological group.
example : letI := Circle.isCoveringMap_exp.coveringGroup 0 Circle.exp_zero
    IsTopologicalGroup ℝ :=
  Circle.isCoveringMap_exp.isTopologicalGroup_coveringGroup Circle.exp_zero

end Topological

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M G : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [SimplyConnectedSpace M] [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [IsTopologicalGroup G] {π : M → G}

-- A real manifold is locally path-connected, so the hypothesis of the construction is automatic.
example : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (H := E) M

-- The covering group is a smooth Lie group and the projection is a smooth homomorphism.
example (hπ : IsCoveringMap π) (hloc : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π) (e₀ : M)
    (he₀ : π e₀ = 1) :
    letI : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (H := E) M
    letI := hπ.coveringGroup e₀ he₀
    LieGroup 𝓘(ℝ, E) ∞ M ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (hπ.coveringMonoidHom e₀ he₀) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (H := E) M
  exact ⟨hπ.lieGroup_coveringGroup hloc he₀, hloc.contMDiff⟩

-- Uniqueness, applied to a covering group and itself: the only automorphism over `G` that is a
-- diffeomorphism is the identity.
example [Group M] [IsTopologicalGroup M] [LocallyPathConnectedSpace M] (f : M →* G)
    (hf : IsCoveringMap f) (hl : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (Φ : M ≃* M)
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (hΦ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ.symm)
    (hfΦ : f ∘ Φ = f) : Φ = MulEquiv.refl M :=
  (IsCoveringMap.existsUnique_mulEquiv f f hf hf hl hl).unique ⟨hΦ, hΦ', hfΦ⟩
    ⟨contMDiff_id, contMDiff_id, rfl⟩

end Smooth

end MathlibExtTest.Geometry.Manifold.Algebra.LieGroupCovering
