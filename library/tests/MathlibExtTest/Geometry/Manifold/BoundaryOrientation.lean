/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Manifold.BoundaryOrientation
import Mathlib.Tactic.NormNum

/-! Regression tests for the actual chart-transition comparison and the low-dimensional signs. -/

open EuclideanHalfSpace Matrix Set
open scoped Manifold

-- For a boundary point in dimension one, there is no tangential contribution to the sign.
example (v : Fin 1 → ℝ) (hv : v 0 < 0) : (Matrix.of fun i _ : Fin 1 => v i).det = v 0 := by
  let B : Matrix (Fin 0) (Fin 0) ℝ := 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j =>
    Fin.cases (v i) (fun k => Fin.cases 0 (fun l => B l k) i) j
  have h := (outward_first_boundary_orientation (n := 0) (M := EuclideanHalfSpace 1)).2.1 B v hv
  have hA : Matrix.of (fun i _ : Fin 1 => v i) = A := by
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  have hdet : A.det = v 0 * B.det := h.1
  rw [hA, hdet]
  simp

-- Even in the same dimension, changing which coordinate is normal can change the model sign.
example : (Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin 1 => 1))).det = -1 :=
  (outward_first_boundary_orientation (n := 1) (M := EuclideanHalfSpace 2)).2.2.1

example : (Matrix.of fun i j : Fin 2 =>
    Fin.cases (if i = Fin.last 1 then -1 else 0)
      (fun k : Fin 1 => if i = k.castSucc then 1 else 0) j : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  have h := (outward_first_boundary_orientation (n := 1) (M := EuclideanHalfSpace 2)).2.2.2
  norm_num at h
  exact h

-- This uses the actual induced boundary chart, not an assumed block matrix.
example {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] (p x y : (𝓡∂ 3).boundary M)
    (hx : (p : M) ∈ (chartAt (EuclideanHalfSpace 3) (x : M)).source)
    (hy : (p : M) ∈ (chartAt (EuclideanHalfSpace 3) (y : M)).source) :
    let I := 𝓡∂ 3
    let f := I.extendCoordChange (chartAt (EuclideanHalfSpace 3) (x : M))
      (chartAt (EuclideanHalfSpace 3) (y : M))
    let D := fderivWithin ℝ f (range I) (extChartAt I (x : M) (p : M))
    let T := fderiv ℝ ((boundaryChartAt x).symm ≫ₕ boundaryChartAt y) (boundaryChartAt x p)
    0 < (Matrix.of fun i j : Fin 3 => D (EuclideanSpace.single j 1) i).det ↔
      0 < (Matrix.of fun i j : Fin 2 => T (EuclideanSpace.single j 1) i).det := by
  obtain ⟨a, ha, _, hdet⟩ := (outward_first_boundary_orientation (n := 2) (M := M)).1 p x y hx hy
  dsimp only
  rw [hdet]
  exact mul_pos_iff_of_pos_left ha
