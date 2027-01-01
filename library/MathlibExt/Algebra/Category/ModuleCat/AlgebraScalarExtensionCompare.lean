/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.AlgebraScalarExtensionAdjunction
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Comparison with native commutative extension of scalars

When the target algebra is commutative, both the generalized tensor functor
and Mathlib's `extendScalars` are actual left adjoints to the same native
restriction functor. Native uniqueness of left adjoints gives their natural
isomorphism. Its unit law identifies the original pure tensors directly.
Commutativity is used for this comparison, not for the generalized functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace ModuleCat

universe u v w

variable (k : Type u) [CommRing k] (E : Type v) [CommRing E] [Algebra k E]

/-- Native uniqueness compares the two actually constructed scalar-extension adjunctions. -/
def algebraScalarExtensionIsoExtendScalars :
    algebraScalarExtension.{u, v, w} k E ≅
      extendScalars.{u, v, max u v w} (algebraMap k E) :=
  Adjunction.leftAdjointUniq (algebraScalarExtensionRestrictAdj.{u, v, w} k E)
    (extendRestrictScalarsAdj.{max u v w, u, v} (algebraMap k E))

/-- The comparison carries the actual generalized unit to the native extension unit. -/
@[reassoc]
theorem algebraScalarExtensionIsoExtendScalars_unit_app
    (X : ModuleCat.{max u v w} k) :
    (algebraScalarExtensionRestrictAdj.{u, v, w} k E).unit.app X ≫
        (restrictScalars.{max u v w, u, v} (algebraMap k E)).map
          ((algebraScalarExtensionIsoExtendScalars.{u, v, w} k E).hom.app X) =
      (extendRestrictScalarsAdj.{max u v w, u, v} (algebraMap k E)).unit.app X :=
  Adjunction.unit_leftAdjointUniq_hom_app
    (algebraScalarExtensionRestrictAdj.{u, v, w} k E)
    (extendRestrictScalarsAdj.{max u v w, u, v} (algebraMap k E)) X

/-- Unit evaluation gives the literal native unit tensor, with its original scalar action. -/
@[simp]
theorem algebraScalarExtensionIsoExtendScalars_hom_one_tmul
    (X : ModuleCat.{max u v w} k) (x : X) :
    (algebraScalarExtensionIsoExtendScalars.{u, v, w} k E).hom.app X ((1 : E) ⊗ₜ[k] x) =
      (1 : E) ⊗ₜ[k, algebraMap k E] x := by
  have h := ConcreteCategory.congr_hom
    (algebraScalarExtensionIsoExtendScalars_unit_app.{u, v, w} k E X) x
  change (algebraScalarExtensionIsoExtendScalars.{u, v, w} k E).hom.app X
      ((1 : E) ⊗ₜ[k] x) = (1 : E) ⊗ₜ[k, algebraMap k E] x at h
  exact h

/-- E-linearity carries every original pure tensor to the corresponding native pure tensor. -/
@[simp]
theorem algebraScalarExtensionIsoExtendScalars_hom_tmul
    (X : ModuleCat.{max u v w} k) (e : E) (x : X) :
    (algebraScalarExtensionIsoExtendScalars.{u, v, w} k E).hom.app X (e ⊗ₜ[k] x) =
      e ⊗ₜ[k, algebraMap k E] x := by
  let Z : ModuleCat.{max u v w} E := (algebraScalarExtension.{u, v, w} k E).obj X
  let Y : ModuleCat.{max u v w} E :=
    (extendScalars.{u, v, max u v w} (algebraMap k E)).obj X
  let f : Z →ₗ[E] Y :=
    ((algebraScalarExtensionIsoExtendScalars.{u, v, w} k E).hom.app X).hom
  let unit : Z := (1 : E) ⊗ₜ[k] x
  let nativeOne : Y := (1 : E) ⊗ₜ[k, algebraMap k E] x
  let nativeTensor : Y := e ⊗ₜ[k, algebraMap k E] x
  have hTensor : (e ⊗ₜ[k] x : Z) = e • unit := by
    change e ⊗ₜ[k] x = e • ((1 : E) ⊗ₜ[k] x : E ⊗[k] X)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hOne : f unit = nativeOne :=
    algebraScalarExtensionIsoExtendScalars_hom_one_tmul.{u, v, w} k E X x
  have hImage : f (e ⊗ₜ[k] x) = (e • nativeOne : Y) :=
    Eq.trans (congrArg f hTensor)
      (Eq.trans (f.map_smul e unit) (congrArg (fun y : Y => e • y) hOne))
  have hNative : (e • nativeOne : Y) = nativeTensor :=
    Eq.trans (ExtendScalars.smul_tmul (algebraMap k E) (M := X) e (1 : E) x)
      (congrArg (fun a : E => (a ⊗ₜ[k, algebraMap k E] x : Y)) (mul_one e))
  change f (e ⊗ₜ[k] x) = nativeTensor
  exact Eq.trans hImage hNative

end ModuleCat
