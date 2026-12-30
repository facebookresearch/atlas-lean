/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedAffineDeRhamModel

/-!
# Weights and mixed maps at the affine de Rham boundary
-/

open CategoryTheory CochainComplex.HomComplex
open scoped ZeroObject
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

universe u

variable {k : Type u} [CommRing k] (Q : AlgebraReplacementFunctor k) (A : SAlg k)
  (M : SimplicialDRModel (Q.functor.obj A))

example : (derived_affine_deRham_model k Q A M).graded.weight (-1) = 0 := rfl

example : (derived_affine_deRham_model k Q A M).graded.epsilon (-1) = 0 := rfl

example (p : ℕ) : (derived_affine_deRham_model k Q A M).graded.weight p =
    (normalizedForms M p)⟦(p : ℤ)⟧ := rfl

example (a : ℤ) :
    ((derived_affine_deRham_model k Q A M).graded.epsilon 0).v a (a - 1) (by omega) =
      mixedComponent M 0 a (a - 1) (by omega) := by
  exact Cochain.mk_v (mixedComponent M 0) _ _ _
