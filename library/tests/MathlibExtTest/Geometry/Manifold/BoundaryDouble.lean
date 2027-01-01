/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.BoundaryDouble
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

open Set Manifold Manifold.BoundaryDouble
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.BoundaryDouble

/-- The endpoint of the closed half-line is a boundary point. -/
private theorem zero_mem_boundary :
    (0 : EuclideanHalfSpace 1) ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) := by
  change (𝓡∂ 1).IsBoundaryPoint _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The point `1` of the closed half-line. -/
private def one : EuclideanHalfSpace 1 := ⟨WithLp.toLp 2 fun _ ↦ 1, zero_le_one⟩

private theorem one_notMem_boundary : one ∉ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) := by
  change ¬(𝓡∂ 1).IsBoundaryPoint _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact zero_ne_one

/-- The two copies of the endpoint are identified. -/
example : inl (𝓡∂ 1) (0 : EuclideanHalfSpace 1) = inr (𝓡∂ 1) 0 :=
  inl_eq_inr zero_mem_boundary

/-- The two copies of an interior point are different. -/
example : inl (𝓡∂ 1) one ≠ inr (𝓡∂ 1) one :=
  fun h ↦ one_notMem_boundary (inl_eq_inr_iff.mp h).2

/-- Without boundary points, the two copies are disjoint. -/
example {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    (h : (𝓡∂ 1).boundary M = ∅) :
    Disjoint (range (inl (𝓡∂ 1) : M → _)) (range (inr (𝓡∂ 1) : M → _)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact (h ▸ (inl_eq_inr_iff.mp hy.symm).2 : x ∈ (∅ : Set M))

/-- The two copies cover the double. -/
example (z : BoundaryDouble (𝓡∂ 1) (EuclideanHalfSpace 1)) :
    z ∈ range (inl (𝓡∂ 1)) ∪ range (inr (𝓡∂ 1)) :=
  (eq_inl_or_eq_inr z).imp (fun h ↦ ⟨_, h.symm⟩) (fun h ↦ ⟨_, h.symm⟩)

/-- The double of the closed half-line has a smooth structure without boundary. -/
example : ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 1))
    (BoundaryDouble (𝓡∂ 1) (EuclideanHalfSpace 1)),
    IsManifold (𝓡 1) ∞ (BoundaryDouble (𝓡∂ 1) (EuclideanHalfSpace 1)) :=
  have he := (𝓡∂ 1).isClosedEmbedding.isEmbedding
  have := he.t2Space
  have := he.secondCountableTopology
  let ⟨_, _, c, h, _⟩ := exists_isManifold_isSmoothEmbedding (EuclideanHalfSpace 1)
  ⟨c, h⟩

/-- The two ends of the closed unit interval are glued in the double, whose two copies are smoothly
embedded for a common smooth structure. -/
example : ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (BoundaryDouble (𝓡∂ 1) (Icc (0 : ℝ) 1)),
    IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (inl (𝓡∂ 1) : Icc (0 : ℝ) 1 → _) ∧
    IsSmoothEmbedding (𝓡∂ 1) (𝓡 1) ∞ (inr (𝓡∂ 1) : Icc (0 : ℝ) 1 → _) :=
  let ⟨_, _, c, _, _, h⟩ := exists_isManifold_isSmoothEmbedding (Icc (0 : ℝ) 1)
  ⟨c, h⟩

example : inl (𝓡∂ 1) (0 : Icc (0 : ℝ) 1) = inr (𝓡∂ 1) 0 ∧
    inl (𝓡∂ 1) (1 : Icc (0 : ℝ) 1) = inr (𝓡∂ 1) 1 := by
  constructor <;> refine inl_eq_inr ?_ <;> rw [boundary_Icc]
  exacts [mem_insert _ _, mem_insert_of_mem _ rfl]

end MathlibExtTest.Geometry.Manifold.BoundaryDouble
