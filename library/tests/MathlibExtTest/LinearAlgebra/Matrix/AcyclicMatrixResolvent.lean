/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.AcyclicMatrixResolvent
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic

open Matrix AcyclicMatrixResolvent

-- Jiří Lebl, Basic Analysis II, v6.3, §8.2, Exercise 8.2.14, p. 33, https://www.jirka.org/ra/.
example (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, j < i → A i j = 0) :
    A.det = ∏ i, A i i := Matrix.det_of_isUpperTriangular ha

-- Two return paths 0→2 and 0→1→2 have weights −1 and +1. Updating edge 2→0 therefore
-- cannot make the matrix singular, even though it creates directed cycles.
private def base : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,0; 1,0,0; -1,1,0]

private theorem update_det (t : ℚ) : (1 - (base + Matrix.single 0 2 t)).det = 1 := by
  rw [Matrix.det_fin_three]; simp [base, Matrix.sub_apply, Matrix.add_apply]

example : (∑ p ∈ Matrix.increasingPaths (0 : Fin 3) 2, Matrix.pathWeight base p) = 0 ∧
    ∀ t : ℚ, IsUnit (1 - (base + Matrix.single 0 2 t)) := by
  have hB (i j : Fin 3) (h : i ≤ j) : base i j = 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [base] at *
  have h := feedback_det hB 0 2 (1 : ℚ)
  rw [update_det, one_mul] at h
  refine ⟨by linarith, fun t => ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, update_det]; exact isUnit_one

-- A unit self-loop at vertex 0 has the opposite behavior: at criticality it erases one
-- equation, so the forcing at that vertex must vanish; its coordinate is then arbitrary.
example (b : Fin 2 → ℚ) :
    (∃ z : Fin 2 → ℚ, (1 - Matrix.single 0 0 1) *ᵥ z = b) ↔ b 0 = 0 := by
  have h := critical_fiber (B := (0 : Matrix (Fin 2) (Fin 2) ℚ)) (by simp) 0 0 1 b (by simp)
  simpa using h.1

example (s : ℚ) : ∃ z : Fin 2 → ℚ,
    ((1 : Matrix (Fin 2) (Fin 2) ℚ) - Matrix.single 0 0 1) *ᵥ z = 0 ∧ z 0 = s := by
  have h := critical_fiber (B := (0 : Matrix (Fin 2) (Fin 2) ℚ)) (by simp) 0 0 1 0 (by simp)
  obtain ⟨hz, he⟩ := h.2 (by simp) s
  exact ⟨_, by simpa only [sub_zero] using hz, he⟩
