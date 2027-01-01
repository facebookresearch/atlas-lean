/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricCoefficientMaps.Raw
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic

/-!
# The coefficient map on a polynomial Hochschild word

Over `ZMod 6`, multiplication by `2` changes the coefficient of the degree-one
word with tail `X`. This is the original coefficient-linear tensor calculation.
-/

noncomputable section

open ModuleCat.Algebra.Hochschild.Symmetric
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.Hochschild.AlgebraLinearRawCoefficientMaps

private abbrev R := ZMod 6

private abbrev A := Polynomial R

private abbrev twiceCoefficient : A →ₗ[A] A := (2 : A) • LinearMap.id

private lemma twiceCoefficient_one : twiceCoefficient (1 : A) = 2 := by
  change (2 : A) * 1 = 2
  exact mul_one _

example :
    ((algebraRawCoefficientMap R A twiceCoefficient).f 1).hom
      ((1 : A) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A))) =
      (2 : A) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A)) := by
  let t : TensorPower R 1 A := PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A))
  have hMap := DFunLike.congr_fun (algebraRawCoefficientMap_f R A twiceCoefficient 1)
    ((1 : A) ⊗ₜ[R] t)
  have hLevel := algebraCoefficientLevelMap_tmul R A twiceCoefficient 1 (1 : A) t
  exact hMap.trans (hLevel.trans
    (congrArg (fun m : A => m ⊗ₜ[R] t) twiceCoefficient_one))


end MathlibExtTest.Algebra.Homology.Hochschild.AlgebraLinearRawCoefficientMaps
