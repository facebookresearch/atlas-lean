/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Free

/-!
# Insertion at the empty word and a one-letter word
-/

open CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
open MathlibExt.CategoryTheory.DGBarDiagonalModels

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k)

example : insert A 0 ≫ initial A (regular A) 0 = 𝟙 _ :=
  insert_initial A 0

example : insert A 1 ≫ terminalFace A (regular A) 1 =
    terminalFace A (regular A) 0 ≫ insert A 0 := by
  have h := insert_face A 0 (Fin.last 1)
  rwa [Fin.succ_last, face_last, face_last] at h

example : insert A 0 ≫ boundary A (regular A) 0 + augment A ≫ sectionZero A = 𝟙 _ :=
  insert_boundary_zero A
