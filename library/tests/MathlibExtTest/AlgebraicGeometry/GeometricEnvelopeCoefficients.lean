/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients

/-! Test multiplication after transporting algebra elements into degree zero. -/

open CategoryTheory
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients

set_option backward.isDefEq.respectTransparency false

universe u

example {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}
    (K : OrdinaryCoefficientSource N A) (i : coefficientCategory N (ordinaryAlgebras.obj A))
    (a b : A) :
    dgComp k (X := i) (Y := i) (Z := i) (p := 0) (q := 0)
      (K.degreeZero.symm a) (K.degreeZero.symm b) (add_zero 0) = K.degreeZero.symm (a * b) := by
  apply K.degreeZero.injective
  rw [degreeZero_comp K, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
