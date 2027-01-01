/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.FaceNaturality

/-!
# Coefficient maps and the diagonal in low lengths
-/

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
open MathlibExt.CategoryTheory.DGBarDiagonalModels

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k) (V : Coeff A)

example (W : Coeff A) (η : DGHom k (-1) V W) :
    (boundary A V 0).f 1 ≫ (applyCoeff A η 0).v 1 0 rfl =
      (applyCoeff A η 1).v 1 0 rfl ≫ (boundary A W 0).f 0 :=
  natural_boundary A η 0 rfl

example (D : EnvelopingModuleModel (diagonal (algebraCategory A))) :
    face A D.module 1 (Fin.last 2) ≫ (diagonalBlock A D 1).hom =
      (diagonalBlock A D 2).hom ≫ barFace A 1 (Fin.last 2) :=
  diagonal_face A D 1 (Fin.last 2)
