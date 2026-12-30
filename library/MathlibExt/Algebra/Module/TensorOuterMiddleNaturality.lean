/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorOuterMiddleAction
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Algebra and coefficient maps for the outer enveloping action

A `k`-algebra homomorphism `φ : A → B` and a `k`-linear map `g : V → W`
give the actual tensor map `A ⊗ (V ⊗ A) → B ⊗ (W ⊗ B)`.
It sends `a ⊗ (x ⊗ b)` to `φ(a) ⊗ (g(x) ⊗ φ(b))` and intertwines the
outer enveloping actions along `Algebra.TensorProduct.map φ φ.op`.

The coordinate comparison uses the constructed outer-action coordinate map.
Only semiring and semimodule structures are required; all carrier universes
are independent. Identity and composition retain the literal tensor maps.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open MulOpposite

namespace TensorProduct.OuterMiddleAction

universe u vA vB vC wV wW wU

variable {k : Type u} [CommSemiring k]
variable {A : Type vA} [Semiring A] [Algebra k A]
variable {B : Type vB} [Semiring B] [Algebra k B]
variable {V : Type wV} [AddCommMonoid V] [Module k V]
variable {W : Type wW} [AddCommMonoid W] [Module k W]

/-- Apply the algebra map to both outer factors and the linear map to the middle factor. -/
def coefficientMap (φ : A →ₐ[k] B) (g : V →ₗ[k] W) :
    A ⊗[k] (V ⊗[k] A) →ₗ[k] B ⊗[k] (W ⊗[k] B) :=
  TensorProduct.map φ.toLinearMap (TensorProduct.map g φ.toLinearMap)

/-- The coefficient map retains the order of the two outer factors. -/
@[simp]
theorem coefficientMap_tmul (φ : A →ₐ[k] B) (g : V →ₗ[k] W)
    (a b : A) (x : V) :
    coefficientMap φ g (a ⊗ₜ[k] (x ⊗ₜ[k] b)) =
      φ a ⊗ₜ[k] (g x ⊗ₜ[k] φ b) := rfl

/-- Identity algebra and coefficient maps give the identity on the actual outer tensor. -/
@[simp]
theorem coefficientMap_id :
    coefficientMap (AlgHom.id k A) (LinearMap.id : V →ₗ[k] V) = LinearMap.id := by
  change TensorProduct.map (LinearMap.id : A →ₗ[k] A)
    (TensorProduct.map (LinearMap.id : V →ₗ[k] V) (LinearMap.id : A →ₗ[k] A)) = _
  rw [TensorProduct.map_id, TensorProduct.map_id]

variable {C : Type vC} [Semiring C] [Algebra k C]
variable {U : Type wU} [AddCommMonoid U] [Module k U]

/-- Composition acts on each original factor by the corresponding composite map. -/
theorem coefficientMap_comp (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C)
    (g : V →ₗ[k] W) (h : W →ₗ[k] U) :
    coefficientMap (ψ.comp φ) (h.comp g) =
      (coefficientMap ψ h).comp (coefficientMap φ g) := by
  change TensorProduct.map (ψ.toLinearMap.comp φ.toLinearMap)
      (TensorProduct.map (h.comp g) (ψ.toLinearMap.comp φ.toLinearMap)) =
    (TensorProduct.map ψ.toLinearMap (TensorProduct.map h ψ.toLinearMap)).comp
      (TensorProduct.map φ.toLinearMap (TensorProduct.map g φ.toLinearMap))
  have hmiddle : TensorProduct.map (h.comp g) (ψ.toLinearMap.comp φ.toLinearMap) =
      (TensorProduct.map h ψ.toLinearMap).comp
        (TensorProduct.map g φ.toLinearMap) :=
    TensorProduct.map_comp h ψ.toLinearMap g φ.toLinearMap
  exact (congrArg
    (fun f : (V ⊗[k] A) →ₗ[k] U ⊗[k] C =>
      TensorProduct.map (ψ.toLinearMap.comp φ.toLinearMap) f) hmiddle).trans
    (TensorProduct.map_comp ψ.toLinearMap (TensorProduct.map h ψ.toLinearMap)
      φ.toLinearMap (TensorProduct.map g φ.toLinearMap))

/-- The same tensor map becomes the enveloping algebra map tensored with the coefficient map
under the actual constructed coordinate equivalences. -/
theorem coefficientMap_coordinate (φ : A →ₐ[k] B) (g : V →ₗ[k] W)
    (y : A ⊗[k] (V ⊗[k] A)) :
    TensorPower.outerTensorCoordinate k B W (coefficientMap φ g y) =
      TensorProduct.map (Algebra.TensorProduct.map φ φ.op).toLinearMap g
        (TensorPower.outerTensorCoordinate k A V y) := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy
    | tmul x b =>
      rw [coefficientMap_tmul, TensorPower.outerTensorCoordinate_tmul,
        TensorPower.outerTensorCoordinate_tmul, TensorProduct.map_tmul]
      change (φ a ⊗ₜ[k] op (φ b)) ⊗ₜ[k] g x =
        (Algebra.TensorProduct.map φ φ.op) (a ⊗ₜ[k] op b) ⊗ₜ[k] g x
      exact congrArg (fun z : B ⊗[k] Bᵐᵒᵖ => z ⊗ₜ[k] g x)
        (Algebra.TensorProduct.map_tmul φ φ.op a (op b)).symm

/-- The constructed outer-module action is regular multiplication in its actual coordinate. -/
theorem coordinate_smul (z : A ⊗[k] Aᵐᵒᵖ) (y : A ⊗[k] (V ⊗[k] A)) :
    letI := outerModule k A V
    TensorPower.outerTensorCoordinate k A V (z • y) =
      z • TensorPower.outerTensorCoordinate k A V y := by
  letI := outerModule k A V
  change TensorPower.outerTensorCoordinate k A V (representation k A V z y) = _
  rw [representation_apply, LinearEquiv.apply_symm_apply]

private theorem regular_coefficientMap_smul (φ : A →ₐ[k] B) (g : V →ₗ[k] W)
    (z : A ⊗[k] Aᵐᵒᵖ) (y : (A ⊗[k] Aᵐᵒᵖ) ⊗[k] V) :
    TensorProduct.map (Algebra.TensorProduct.map φ φ.op).toLinearMap g (z • y) =
      (Algebra.TensorProduct.map φ φ.op) z •
        TensorProduct.map (Algebra.TensorProduct.map φ φ.op).toLinearMap g y := by
  induction y using TensorProduct.inductionOn with
  | add y t hy ht => simp only [smul_add, map_add, hy, ht]
  | tmul a x =>
    rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.smul_tmul']
    change (Algebra.TensorProduct.map φ φ.op) (z * a) ⊗ₜ[k] g x =
      ((Algebra.TensorProduct.map φ φ.op) z *
        (Algebra.TensorProduct.map φ φ.op) a) ⊗ₜ[k] g x
    rw [map_mul]

/-- The coefficient map is compatible with the actual outer enveloping action along the
native tensor algebra map induced by `φ` on both outer algebras. -/
theorem coefficientMap_smul (φ : A →ₐ[k] B) (g : V →ₗ[k] W)
    (z : A ⊗[k] Aᵐᵒᵖ) (y : A ⊗[k] (V ⊗[k] A)) :
    letI := outerModule k A V
    letI := outerModule k B W
    coefficientMap φ g (z • y) =
      (Algebra.TensorProduct.map φ φ.op) z • coefficientMap φ g y := by
  letI := outerModule k A V
  letI := outerModule k B W
  apply (TensorPower.outerTensorCoordinate k B W).injective
  rw [coefficientMap_coordinate, coordinate_smul, coordinate_smul,
    regular_coefficientMap_smul, coefficientMap_coordinate]

/-- The fixed-algebra coefficient map has the native base-change reader in enveloping
coordinates. The enveloping algebra itself need not be commutative. -/
theorem coefficientMap_coordinate_baseChange (g : V →ₗ[k] W)
    (y : A ⊗[k] (V ⊗[k] A)) :
    TensorPower.outerTensorCoordinate k A W (coefficientMap (AlgHom.id k A) g y) =
      g.baseChange (A ⊗[k] Aᵐᵒᵖ) (TensorPower.outerTensorCoordinate k A V y) := by
  have he :
      (Algebra.TensorProduct.map (AlgHom.id k A) (AlgHom.id k A).op).toLinearMap =
        (LinearMap.id : (A ⊗[k] Aᵐᵒᵖ) →ₗ[k] A ⊗[k] Aᵐᵒᵖ) := by
    change (Algebra.TensorProduct.map (AlgHom.id k A)
      (AlgHom.id k Aᵐᵒᵖ)).toLinearMap = _
    apply LinearMap.ext
    intro t
    have hId : Algebra.TensorProduct.map (AlgHom.id k A) (AlgHom.id k Aᵐᵒᵖ) =
        AlgHom.id k (A ⊗[k] Aᵐᵒᵖ) := Algebra.TensorProduct.map_id
    exact congrArg
      (fun f : (A ⊗[k] Aᵐᵒᵖ) →ₐ[k] A ⊗[k] Aᵐᵒᵖ => f t) hId
  calc
    TensorPower.outerTensorCoordinate k A W (coefficientMap (AlgHom.id k A) g y) =
        TensorProduct.map
          (Algebra.TensorProduct.map (AlgHom.id k A) (AlgHom.id k A).op).toLinearMap g
          (TensorPower.outerTensorCoordinate k A V y) := coefficientMap_coordinate _ _ _
    _ = TensorProduct.map
        (LinearMap.id : (A ⊗[k] Aᵐᵒᵖ) →ₗ[k] A ⊗[k] Aᵐᵒᵖ) g
        (TensorPower.outerTensorCoordinate k A V y) := by rw [he]
    _ = g.baseChange (A ⊗[k] Aᵐᵒᵖ) (TensorPower.outerTensorCoordinate k A V y) :=
      congrFun (LinearMap.baseChange_eq_lTensor (A := A ⊗[k] Aᵐᵒᵖ) (f := g)).symm
        (TensorPower.outerTensorCoordinate k A V y)

/-- Bundle the same coefficient map as a semilinear map for the actual enveloping rings. -/
def relativeCoefficientMap (φ : A →ₐ[k] B) (g : V →ₗ[k] W) :
    letI := outerModule k A V
    letI := outerModule k B W
    A ⊗[k] (V ⊗[k] A) →ₛₗ[(Algebra.TensorProduct.map φ φ.op).toRingHom]
      B ⊗[k] (W ⊗[k] B) := by
  letI := outerModule k A V
  letI := outerModule k B W
  exact
    { toFun := coefficientMap φ g
      map_add' := fun y z => (coefficientMap φ g).map_add y z
      map_smul' := fun z y => coefficientMap_smul φ g z y }

/-- The relative module morphism retains the literal native tensor-map function. -/
@[simp]
theorem relativeCoefficientMap_apply (φ : A →ₐ[k] B) (g : V →ₗ[k] W)
    (y : A ⊗[k] (V ⊗[k] A)) :
    letI := outerModule k A V
    letI := outerModule k B W
    relativeCoefficientMap φ g y = coefficientMap φ g y := rfl

end TensorProduct.OuterMiddleAction
