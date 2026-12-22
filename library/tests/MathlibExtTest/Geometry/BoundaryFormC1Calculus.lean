/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.BoundaryFormC1Calculus

/-! # Boundary form calculus: low dimensions and extreme degrees -/

open WantedExt.Geometry.BoundaryDifferentialFormsWanted Set
open scoped Manifold ContDiff

-- The empty wedge is the unit, not the zero function.
example (i : Fin 0 → Fin 1) (v : Fin 0 → EuclideanSpace ℝ (Fin 1)) :
    coordinateWedge i v = 1 := by
  simp [coordinateWedge]
  rfl

-- Absolute value admits an ambient C¹ representative on the closed half-line,
-- even though the given function itself is not differentiable at the origin.
example : LocalC1 {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} (fun x ↦ |x 0|) := by
  intro x _
  refine ⟨univ, fun y ↦ y 0, isOpen_univ, mem_univ _, ?_, fun y hy ↦ (abs_of_nonneg hy.1).symm⟩
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffOn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M]

-- In dimension one there is no tangential index for a one-form.
example (α : Form 1 M 1) (p : {q : M // (𝓡∂ 1).IsBoundaryPoint q}) (e : Chart 1 M)
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ M) (hp : p.val ∈ e.source)
    (w : Fin 1 → EuclideanSpace ℝ (Fin 1)) (hw : ∀ r, w r 0 = 0) :
    chartForm α e (e.extend (𝓡∂ 1) p.val) w = 0 := by
  obtain ⟨_, h, hsum⟩ := (boundaryFormC1Calculus 1 M).trace_coordinates 1 α p e he hp w hw
  refine h.symm.trans (hsum.trans (Finset.sum_eq_zero ?_))
  intro i hi
  exact ((Finset.mem_filter.mp hi).2 0 (Subsingleton.elim _ _)).elim

-- A degree above the dimension has no coefficients to check.
example (α : Form 1 M 2) : IsContinuousOn (exteriorDerivative α) univ := by
  apply (boundaryFormC1Calculus 1 M).derivative_continuous
  intro _ i
  exact (zero_ne_one (i.injective (Subsingleton.elim (i 0) (i 1)))).elim
