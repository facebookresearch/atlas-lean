/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Polytope.EulerPoincare
import MathlibExt.Geometry.Polytope.GaleEvenness

/-!
# Tests for the Euler–Poincaré relation

A point in the line and the moment-curve segment, triangle, and tetrahedron test the
intrinsic dimension, the signs, and the contribution of the polytope itself.
-/

open MathlibExt.Geometry.Polytope MathlibExt.Geometry.Polytope.FaceNumbersWanted

private noncomputable def sample (d : ℕ) := cyclicVertices d (fun i : Fin (d + 1) => (i.val : ℝ))

private theorem sample_nonempty (d : ℕ) : (sample d).Nonempty :=
  Finset.image_nonempty.mpr Finset.univ_nonempty

private theorem sample_dim (d : ℕ) : dim (sample d) = d :=
  dim_cyclicSimplex (fun i j h => Fin.ext (show i.val = j.val from Nat.cast_injective h))

example : faceNumber ({0} : Finset (EuclideanSpace ℝ (Fin 1))) 0 = 1 := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin 1)) := {0}
  have h := euler_poincare (n := 1) (s := s) (hs := Finset.singleton_nonempty _)
  have hd : dim s = 0 := by simp [dim, s]
  rw [hd] at h
  simpa using h

example : (faceNumber (sample 1) 0 : ℤ) - faceNumber (sample 1) 1 = 1 := by
  have h := euler_poincare (n := 1) (s := sample 1) (hs := sample_nonempty 1)
  rw [sample_dim] at h
  simpa [Finset.sum_range_succ, sub_eq_add_neg] using h

example : (faceNumber (sample 2) 0 : ℤ) - faceNumber (sample 2) 1 +
    faceNumber (sample 2) 2 = 1 := by
  have h := euler_poincare (n := 2) (s := sample 2) (hs := sample_nonempty 2)
  rw [sample_dim] at h
  simpa [Finset.sum_range_succ, sub_eq_add_neg] using h

example : (faceNumber (sample 3) 0 : ℤ) - faceNumber (sample 3) 1 + faceNumber (sample 3) 2 -
    faceNumber (sample 3) 3 = 1 := by
  have h := euler_poincare (n := 3) (s := sample 3) (hs := sample_nonempty 3)
  rw [sample_dim] at h
  simpa [Finset.sum_range_succ, sub_eq_add_neg] using h
