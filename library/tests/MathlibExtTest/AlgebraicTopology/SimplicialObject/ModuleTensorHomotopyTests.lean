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

public import MathlibExt.AlgebraicTopology.SimplicialObject.ModuleTensorHomotopy

/-!
# Tensor component of a reflexive simplicial homotopy

Tensoring the homotopy of multiplication by two with the constant integer
module carries `3 ⊗ₜ 5` to `6 ⊗ₜ 5`. The tensor unit map reads the actual
nonzero value `30`.
-/

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial TensorProduct

namespace ModuleTensorHomotopyTests

private abbrev I : ModuleCat ℤ := ModuleCat.of ℤ ℤ
private abbrev X := (SimplicialObject.const (ModuleCat ℤ)).obj I

private def twice : I ⟶ I := ModuleCat.ofHom (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ)
private abbrev f : X ⟶ X := (SimplicialObject.const (ModuleCat ℤ)).map twice
private abbrev H : SimplicialObject.Homotopy f f := SimplicialObject.Homotopy.refl f

private def input : X _⦋0⦌ ⊗[ℤ] X _⦋0⦌ := (3 : ℤ) ⊗ₜ[ℤ] (5 : ℤ)
public def value : ℤ ⊗[ℤ] ℤ := ((H.moduleTensorRight X).h (0 : Fin 1)).hom input

private lemma twice_app_three : (H.h (0 : Fin 1)).hom (3 : ℤ) = (6 : ℤ) := by
  change ((𝟙 I ≫ twice).hom (3 : ℤ)) = (6 : ℤ)
  rw [Category.id_comp]
  change ((2 : ℕ) • (3 : ℤ)) = 6
  decide

private lemma constant_degeneracy_five : (X.σ (0 : Fin 1)).hom (5 : ℤ) = (5 : ℤ) := rfl

private lemma value_eq_tensor : value = (6 : ℤ) ⊗ₜ[ℤ] (5 : ℤ) := by
  change ((H.moduleTensorRight X).h (0 : Fin 1)).hom ((3 : ℤ) ⊗ₜ[ℤ] (5 : ℤ)) = _
  rw [SimplicialObject.Homotopy.moduleTensorRight_h_tmul, twice_app_three, constant_degeneracy_five]

/-- The original tensor homotopy component has integer coordinate thirty. -/
public theorem tensor_homotopy_component_value : (TensorProduct.lid ℤ ℤ) value = (30 : ℤ) := by
  rw [value_eq_tensor, TensorProduct.lid_tmul]
  decide

/-- The transported component sends this original tensor to a nonzero element. -/
public theorem tensor_homotopy_component_ne_zero : value ≠ 0 := by
  intro h
  have hv := tensor_homotopy_component_value
  rw [h, map_zero] at hv
  exact (by decide : (0 : ℤ) ≠ 30) hv

end ModuleTensorHomotopyTests
