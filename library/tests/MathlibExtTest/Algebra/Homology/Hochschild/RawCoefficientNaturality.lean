/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricPairingNaturality.Raw
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum

/-!
# Actual torsion coefficient maps in symmetric Hochschild chains

The algebra is Polynomial ℤ and the coefficient is ULift (ZMod 4), acted
on by evaluation at zero. The coefficient map is multiplication by the
polynomial scalar three. It sends the nonzero coefficient three to one.
The coefficient-first tensor formula uses the native raw chain map.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct MonoidalCategory

namespace MathlibExtTest.HochschildSymmetricNaturality

private abbrev A := Polynomial ℤ
private abbrev M := ULift.{1} (ZMod 4)

local instance : Module A M :=
  Module.compHom M (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 4)) 0)

local instance : MonoidalCategoryStruct (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 1} (R := ℤ)
local instance : MonoidalCategory (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 1} (R := ℤ)
local instance : MonoidalPreadditive (ModuleCat.{1} ℤ) :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 1} (R := ℤ)

private def tripleA : M →ₗ[A] M := (3 : A) • LinearMap.id
private def triple : M →ₗ[ℤ] M := tripleA.restrictScalars ℤ

private theorem triple_compatible (a : A) (m : M) :
    triple (a • m) = (AlgHom.id ℤ A) a • triple m :=
  tripleA.map_smul a m

private theorem triple_three : triple (ULift.up (3 : ZMod 4)) = ULift.up (1 : ZMod 4) := by
  change (3 : A) • (ULift.up (3 : ZMod 4) : M) = ULift.up (1 : ZMod 4)
  rw [show (3 : A) = (2 : A) + 1 by norm_num, add_smul, two_smul, one_smul]
  decide

private abbrev raw := ModuleCat.Algebra.Hochschild.Symmetric.chainComplex ℤ A M
private abbrev regular :=
  ModuleCat.Algebra.Hochschild.Symmetric.chainComplex ℤ A (ULift.{1} A)

private def coefficientThree : M ⊗[ℤ] TensorPower ℤ 0 A :=
  ULift.up (3 : ZMod 4) ⊗ₜ[ℤ]
    PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)

private def coefficientOne : M ⊗[ℤ] TensorPower ℤ 0 A :=
  ULift.up (1 : ZMod 4) ⊗ₜ[ℤ]
    PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)

private theorem coefficientThree_ne_zero : coefficientThree ≠ 0 := by
  let e₀ : TensorPower ℤ 0 A ≃ₗ[ℤ] ℤ := PiTensorProduct.isEmptyEquiv (Fin 0)
  let e : (M ⊗[ℤ] TensorPower ℤ 0 A) ≃ₗ[ℤ] M :=
    (TensorProduct.congr (LinearEquiv.refl ℤ M) e₀).trans (TensorProduct.rid ℤ M)
  have unit_eval {T : Type} [AddCommGroup T] [Module ℤ T]
      (η : T ≃ₗ[ℤ] ℤ) (m : M) (t : T) (ht : η t = 1) :
      ((TensorProduct.congr (LinearEquiv.refl ℤ M) η).trans (TensorProduct.rid ℤ M))
        (m ⊗ₜ[ℤ] t) = m := by
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      ht, TensorProduct.rid_tmul, one_smul]
  have he : e coefficientThree = ULift.up (3 : ZMod 4) := by
    exact unit_eval e₀ (ULift.up (3 : ZMod 4))
      (PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i))
      (PiTensorProduct.isEmptyEquiv_apply_tprod (R := ℤ) (Fin 0)
        (fun i : Fin 0 => Fin.elim0 i))
  intro hz
  have hthree : (ULift.up (3 : ZMod 4) : M) = 0 := by
    exact he.symm.trans ((congrArg e hz).trans (map_zero e))
  exact (by decide : (ULift.up (3 : ZMod 4) : M) ≠ 0) hthree

-- A genuine map value in the nonzero original degree-zero coefficient.
example :
    ((ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap
      (AlgHom.id ℤ A) triple triple_compatible).f 0).hom coefficientThree = coefficientOne := by
  rw [ModuleCat.Algebra.Hochschild.Symmetric.coefficientChainMap_f]
  change ModuleCat.Algebra.Hochschild.linearMap (AlgHom.id ℤ A).toNonUnitalAlgHom
    triple 0 coefficientThree = coefficientOne
  dsimp only [coefficientThree, coefficientOne]
  rw [ModuleCat.Algebra.Hochschild.linearMap_tprod, triple_three]
  rfl

example : coefficientThree ≠ 0 := coefficientThree_ne_zero

end MathlibExtTest.HochschildSymmetricNaturality
