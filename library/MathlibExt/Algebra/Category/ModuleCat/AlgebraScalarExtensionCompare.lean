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
  have ht : e ⊗ₜ[k] x = e • ((1 : E) ⊗ₜ[k] x : E ⊗[k] X) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  calc
    (algebraScalarExtensionIsoExtendScalars.{u, v, w} k E).hom.app X (e ⊗ₜ[k] x) =
        (algebraScalarExtensionIsoExtendScalars.{u, v, w} k E).hom.app X
          (e • ((1 : E) ⊗ₜ[k] x : E ⊗[k] X)) := congrArg _ ht
    _ = e • (algebraScalarExtensionIsoExtendScalars.{u, v, w} k E).hom.app X
        ((1 : E) ⊗ₜ[k] x) :=
      ((algebraScalarExtensionIsoExtendScalars.{u, v, w} k E).hom.app X).hom.map_smul e _
    _ = e • ((1 : E) ⊗ₜ[k, algebraMap k E] x :
        (extendScalars.{u, v, max u v w} (algebraMap k E)).obj X) :=
      congrArg
        (fun y : (extendScalars.{u, v, max u v w} (algebraMap k E)).obj X => e • y)
        (algebraScalarExtensionIsoExtendScalars_hom_one_tmul.{u, v, w} k E X x)
    _ = e ⊗ₜ[k, algebraMap k E] x := by rw [ExtendScalars.smul_tmul, mul_one]

end ModuleCat
