/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.LinearAlgebra.PolarComplexStructure

/-! # Tests for the definitions of `MathlibExt.LinearAlgebra.PolarComplexStructure` -/

namespace MathlibExtTest.LinearAlgebra.PolarComplexStructure

open AlmostComplexStructure

-- The bilinear form of a compatible complex structure evaluates as $g_J(u, v) = \omega(u, Jv)$.
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (hω : ω.IsAlt ∧ ω.Nondegenerate)
    (hV : ∃ m, 1 ≤ m ∧ Module.finrank ℝ V = 2 * m) (J : V →L[ℝ] V)
    (hJ : J ∈ compatibleSet ω hω hV) (u v : V) :
    compatibleMetric ω hω hV J hJ u v = ω u (J v) := by
  simp [compatibleMetric]

-- Compatible structures are tame.
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (hω : ω.IsAlt ∧ ω.Nondegenerate)
    (hV : ∃ m, 1 ≤ m ∧ Module.finrank ℝ V = 2 * m) : compatibleSet ω hω hV ⊆ tameSet ω hω hV := by
  rintro T ⟨J, hJ, rfl⟩
  exact ⟨J, hJ.1, rfl⟩

-- The Euclidean inner product on `ℝ²` lies in the cone of inner products.
example : innerSL ℝ ∈ innerProductCone (EuclideanSpace ℝ (Fin 2)) ⟨1, le_rfl, by simp⟩ := by
  refine ⟨fun u v => ?_, fun v hv => ?_⟩
  · rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  · rw [innerSL_apply_apply]
    exact real_inner_self_pos.2 hv

-- The identity matrix lies in the unitary part of the symplectic group.
example (n : ℕ) (hn : 1 ≤ n) :
    (1 : Matrix.symplecticGroup (Fin n) ℝ) ∈ Matrix.symplecticUnitary n hn := by
  simp [Matrix.symplecticUnitary]

end MathlibExtTest.LinearAlgebra.PolarComplexStructure
