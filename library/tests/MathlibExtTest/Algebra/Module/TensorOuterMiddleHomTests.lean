/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Module.TensorOuterMiddleHom
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Data.ZMod.Basic

/-!
# Universal enveloping Hom on a torsion middle module

Take A = Mat₂(ℤ) and V = ℤ/6. The target is the actual outer-module tensor
A ⊗ (V ⊗ A). A direct E-linear map is twice its identity. An independent
matrix-entry tensor detector reads two on its universal Hom coordinate.
The nonidentity coefficient map three times the identity changes this
readout to zero through the coefficient-postcomposition equation.
-/

noncomputable section
open scoped TensorProduct
open TensorProduct.OuterMiddleAction

namespace MathlibExtTest.TensorOuterMiddleHom

private abbrev k := ℤ
private abbrev A := Matrix (Fin 2) (Fin 2) k
private abbrev V := ZMod 6
private abbrev X := A ⊗[k] (V ⊗[k] A)
private abbrev E := A ⊗[k] Aᵐᵒᵖ

private def entry : A →ₗ[k] k where
  toFun a := a 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def innerRead : V ⊗[k] A →ₗ[k] V :=
  TensorProduct.lift ((entry.smulRight (LinearMap.id : V →ₗ[k] V)).flip)

private def read : X →ₗ[k] V :=
  TensorProduct.lift (entry.smulRight innerRead)

private def seed (v : V) : X := (1 : A) ⊗ₜ[k] (v ⊗ₜ[k] (1 : A))

private lemma read_seed (v : V) : read (seed v) = v := by
  have hEntry : entry (1 : A) = 1 := by
    change (1 : A) 0 0 = 1
    exact Matrix.one_apply_eq (0 : Fin 2)
  have hInner : innerRead (v ⊗ₜ[k] (1 : A)) = v := by
    change TensorProduct.lift ((entry.smulRight (LinearMap.id : V →ₗ[k] V)).flip)
      (v ⊗ₜ[k] (1 : A)) = v
    rw [TensorProduct.lift.tmul]
    change entry (1 : A) • v = v
    rw [hEntry, one_smul]
  change TensorProduct.lift (entry.smulRight innerRead) ((1 : A) ⊗ₜ[k] (v ⊗ₜ[k] (1 : A))) = v
  rw [TensorProduct.lift.tmul]
  change entry (1 : A) • innerRead (v ⊗ₜ[k] (1 : A)) = v
  rw [hEntry, one_smul, hInner]

local instance : Module E X := outerModule k A V
local instance : IsScalarTower k E X := scalarTower k A V

private def direct : X →ₗ[E] X := LinearMap.id + LinearMap.id
private def coefficient : X →ₗ[E] X := LinearMap.id + LinearMap.id + LinearMap.id

private lemma direct_seed_read : read (direct (seed (1 : V))) = (2 : V) := by
  simpa only [direct, LinearMap.add_apply, LinearMap.id_apply, map_add, read_seed] using
    (by decide : (1 : V) + 1 = 2)

private lemma coefficient_seed_read : read (coefficient (seed (1 : V))) = (3 : V) := by
  simpa only [coefficient, LinearMap.add_apply, LinearMap.id_apply, map_add, read_seed] using
    (by decide : ((1 : V) + 1) + 1 = 3)

private lemma coefficient_ne_id : coefficient ≠ (LinearMap.id : X →ₗ[E] X) := by
  intro h
  have hr := congrArg (fun f : X →ₗ[E] X => read (f (seed (1 : V)))) h
  change read (coefficient (seed (1 : V))) = read (seed (1 : V)) at hr
  rw [coefficient_seed_read, read_seed] at hr
  exact (by decide : (3 : V) ≠ 1) hr

private lemma coefficient_ne_zero : coefficient ≠ (0 : X →ₗ[E] X) := by
  intro h
  have hr := coefficient_seed_read
  rw [h, LinearMap.zero_apply, map_zero] at hr
  exact (by decide : (0 : V) ≠ 3) hr

private abbrev universal :=
  @homEquiv k inferInstance A inferInstance inferInstance V inferInstance inferInstance
    X inferInstance inferInstance (outerModule k A V) (scalarTower k A V)

private lemma universal_read : read (universal direct (1 : V)) = (2 : V) := by
  have h := @homEquiv_apply k inferInstance A inferInstance inferInstance V
    inferInstance inferInstance X inferInstance inferInstance
    (outerModule k A V) (scalarTower k A V) direct (1 : V)
  change universal direct (1 : V) = direct (seed (1 : V)) at h
  exact (congrArg read h).trans direct_seed_read

private lemma universal_post_read :
    read (universal (coefficient.comp direct) (1 : V)) = 0 := by
  have h := @homEquiv_postcomp k inferInstance A inferInstance inferInstance V
    inferInstance inferInstance X inferInstance inferInstance
    (outerModule k A V) (scalarTower k A V) X inferInstance inferInstance
    (outerModule k A V) (scalarTower k A V) coefficient direct
  have h₁ := congrArg (fun g : V →ₗ[k] X => read (g (1 : V))) h
  change read (universal (coefficient.comp direct) (1 : V)) =
    read (coefficient (universal direct (1 : V))) at h₁
  have hr : read (coefficient (universal direct (1 : V))) = 0 := by
    simpa only [coefficient, LinearMap.add_apply, LinearMap.id_apply, map_add,
      universal_read] using (by decide : ((2 : V) + 2) + 2 = 0)
  exact h₁.trans hr

example : (6 : ℤ) • (1 : V) = 0 ∧ (1 : V) ≠ 0 ∧
    read (universal direct (1 : V)) = (2 : V) ∧ universal direct (1 : V) ≠ 0 := by
  refine ⟨by decide, by decide, universal_read, ?_⟩
  intro h
  have hr := universal_read
  rw [h, map_zero] at hr
  exact (by decide : (0 : V) ≠ 2) hr

example : coefficient ≠ (LinearMap.id : X →ₗ[E] X) ∧ coefficient ≠ 0 ∧
    read (universal (coefficient.comp direct) (1 : V)) = 0 :=
  ⟨coefficient_ne_id, coefficient_ne_zero, universal_post_read⟩

end MathlibExtTest.TensorOuterMiddleHom
