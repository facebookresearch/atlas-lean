/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.FaceRelations

/-!
# Coefficient faces in low lengths
-/

open CategoryTheory
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
open MathlibExt.CategoryTheory.DGBarDiagonalModels

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k) (V : Coeff A)

example : terminalFace A V 1 ≫ initial A V 0 = initial A V 1 ≫ terminalFace A V 0 := by
  have h := face_rel A V 0 0 (Fin.last _) (Fin.zero_le _)
  rw [Fin.succ_last, face_last, face_last, Fin.castSucc_zero] at h
  have e (l : ℕ) : face A V l 0 = initial A V l :=
    (face_castSucc A V l 0).trans (straight_zero A V l)
  rwa [e, e] at h

example : boundary A V 1 ≫ boundary A V 0 = 0 :=
  boundary_sq A V 0
