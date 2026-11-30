/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CommutingScalars
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public meta import Mathlib.Tactic.NormNum

noncomputable section

open ChevalleyEilenberg
open scoped TensorProduct

namespace MathlibExtTest.AdjointCoinvariantAction

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
local instance : LieRing Mat := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ Mat := LieAlgebra.ofAssociativeAlgebra
local instance : LieRingModule Mat Mat := lieRingSelfModule
local instance : LieModule ℤ Mat Mat := lieAlgebraSelfModule

private def e01 : Mat := !![0, 1; 0, 0]
private def e10 : Mat := !![0, 0; 1, 0]

private def oneWord (m : Mat) : ⋀[ℤ]^1 Mat := exteriorPower.ιMulti ℤ 1 (fun _ => m)

private abbrev X := LieModuleCat.of ℤ Mat Mat
private def rho : ℤ →+* Module.End ℤ X := (Algebra.lsmul (A := ℤ) ℤ ℤ X).toRingHom
private lemma rho_commutes (r : ℤ) (x : Mat) (m : X) : rho r ⁅x, m⁆ = ⁅x, rho r m⁆ := by
  change r • ⁅x, m⁆ = ⁅x, r • m⁆
  rw [lie_smul]
private def entry (i j : Fin 2) : Mat →ₗ[ℤ] ℤ where
  toFun m := m i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def readAction : ((⋀[ℤ]^1 Mat) ⊗[ℤ] Mat) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp (TensorProduct.map
    ((entry 0 1).comp (exteriorPower.oneEquiv ℤ Mat).toLinearMap) (entry 1 0))

example : readAction (coefficientDegreeRingAction ℤ Mat X rho rho_commutes 1 2
    (oneWord e01 ⊗ₜ[ℤ] e10)) = 2 := by
  have h : coefficientDegreeRingAction ℤ Mat X rho rho_commutes 1 2
      (oneWord e01 ⊗ₜ[ℤ] e10) = oneWord e01 ⊗ₜ[ℤ] (2 • e10) :=
    coefficientComplexRingAction_f_tmul ℤ Mat X rho rho_commutes 2 1 (oneWord e01) e10
  rw [h]
  change (TensorProduct.lid ℤ ℤ) (TensorProduct.map
    ((entry 0 1).comp (exteriorPower.oneEquiv ℤ Mat).toLinearMap) (entry 1 0)
      (oneWord e01 ⊗ₜ[ℤ] (2 • e10))) = 2
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  change (exteriorPower.oneEquiv ℤ Mat (oneWord e01)) 0 1 * (2 • e10) 1 0 = 2
  have he : exteriorPower.oneEquiv ℤ Mat (oneWord e01) = e01 := by simp [oneWord]
  rw [he]
  norm_num [e01, e10]

end MathlibExtTest.AdjointCoinvariantAction
