/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.PseudoinverseSingularExpansion
import Mathlib.Analysis.InnerProductSpace.LinearMap

open InnerProductSpace

namespace MathlibExtTest.Analysis.InnerProductSpace.PseudoinverseSingularExpansion

-- The rank-one operator with coefficient two inverts that coefficient, not the residual.
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (u : E) (v w : F)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x : E) :
    let T := (2 : ℂ) • (rankOne ℂ v u).toLinearMap
    (x ∈ T.kerᗮ ∧ w - T x ∈ T.rangeᗮ) ↔ x = (inner ℂ v w / 2) • u := by
  let T := (2 : ℂ) • (rankOne ℂ v u).toLinearMap
  have he : Orthonormal ℂ (fun _ : Unit ↦ u) := orthonormal_subsingleton_iff.mpr fun _ ↦ hu
  have hf : Orthonormal ℂ (fun _ : Unit ↦ v) := orthonormal_subsingleton_iff.mpr fun _ ↦ hv
  simpa [T] using T.pseudoinverse_singular_expansion_iff (s := fun _ : Unit ↦ 2) (by norm_num) he hf
    (by intro z; simp [T, smul_smul]) w x

-- With no positive singular values the pseudoinverse is zero, even for nonzero data.
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (w : F) (x : E) :
    let T := (0 : E →ₗ[ℝ] F)
    (x ∈ T.kerᗮ ∧ w - T x ∈ T.rangeᗮ) ↔ x = 0 := by
  have h := (0 : E →ₗ[ℝ] F).pseudoinverse_singular_expansion_iff
    (s := fun _ : Fin 0 ↦ 1) (fun i ↦ i.elim0) (Orthonormal.of_isEmpty (fun _ : Fin 0 ↦ (0 : E)))
    (Orthonormal.of_isEmpty (fun _ : Fin 0 ↦ (0 : F))) (by simp) w x
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using h

end MathlibExtTest.Analysis.InnerProductSpace.PseudoinverseSingularExpansion
