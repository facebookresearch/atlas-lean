/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.GaussianKernelVectorField
import Mathlib.Tactic.NormNum

/-!
# Tests for the Gaussian-kernel vector field

The field is evaluated at its control point and with no control points; for a field with one control
point, the Jacobian is checked to vanish at the control point and the divergence and the curl are
written out; the trace of `-1` is checked to be negative; and the saddle of negative trace is
unpacked.
-/

open Domains.Biology.SystemsBiology.GaussianKernelVectorField

-- At its only control point the field equals the coefficient vector, since the kernel is `1`.
example (w : ℝ) (hw : 0 < w) (p q : EuclideanSpace ℝ (Fin 2)) :
    gaussianKernelField w hw ![p] ![q] p = q := by
  rw [gaussianKernelField_apply]
  simp

-- With no control points the field vanishes.
example (w : ℝ) (hw : 0 < w) (x : EuclideanSpace ℝ (Fin 3)) :
    gaussianKernelField w hw (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 3)) Fin.elim0 x = 0 := by
  rw [gaussianKernelField_apply]
  simp

-- The divergence of a field with one control point `p` and coefficient `q`.
example (w : ℝ) (hw : 0 < w) (p q x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (Matrix.of fun a b : Fin 2 =>
        fderiv ℝ (gaussianKernelField w hw ![p] ![q]) x (EuclideanSpace.single b 1) a) =
      -2 * w * (Real.exp (-(w * ‖x - p‖ ^ 2)) * inner ℝ (x - p) q) := by
  rw [divergence]
  simp

-- The Jacobian of a field with one control point vanishes at the control point.
example (w : ℝ) (hw : 0 < w) (p q : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
    fderiv ℝ (gaussianKernelField w hw ![p] ![q]) p (EuclideanSpace.single b 1) a = 0 := by
  rw [(jacobian w hw ![p] ![q] p).2.2]
  simp [Matrix.mul_apply]

-- The curl of a field with one control point `p` and coefficient `q`.
example (w : ℝ) (hw : 0 < w) (p q x : EuclideanSpace ℝ (Fin 3)) (J : Fin 3 → Fin 3 → ℝ)
    (hJ : ∀ a b, J a b =
      fderiv ℝ (gaussianKernelField w hw ![p] ![q]) x (EuclideanSpace.single b 1) a) :
    ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1] =
      (-2 * w) • (Real.exp (-(w * ‖x - p‖ ^ 2)) • crossProduct (⇑(x - p)) (⇑q)) := by
  rw [curl w hw ![p] ![q] x J hJ]
  simp

-- Every eigenvalue of `-1` is `-1`, so its trace is negative.
example : (-1 : Matrix (Fin 2) (Fin 2) ℝ).trace < 0 := by
  refine trace_neg_of_forall_re_neg _ fun μ hμ => ?_
  have hmap : (-1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) =
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (-1) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
  rw [hmap, spectrum.scalar_eq, Set.mem_singleton_iff] at hμ
  rw [hμ]
  norm_num

-- The saddle `diag(-2, 1)` has negative trace.
example : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.trace < 0 :=
  let ⟨A, hA, _⟩ := exists_trace_neg_not_attracting
  ⟨A, hA⟩
