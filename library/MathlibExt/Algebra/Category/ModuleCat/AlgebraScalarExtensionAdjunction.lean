/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.AlgebraScalarExtension
public import MathlibExt.LinearAlgebra.TensorProduct.AlgebraTensorHom
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The scalar-extension adjunction for a noncommutative algebra

The actual tensor functor `E ⊗[k] -` is left adjoint to native restriction
along the given `algebraMap k E`. Its hom equivalence is the independent
tensor-Hom equivalence, using the native restricted `k`-module
structure on the target. Unit evaluation and tensor lifting give the actual
unit and counit, with no commutativity premise on the target algebra.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra
open TensorProduct.AlgebraTensorModule

namespace ModuleCat.AlgebraScalarExtension

universe u v w

variable (k : Type u) [CommRing k] (E : Type v) [Ring E] [Algebra k E]

/-- The native tensor-Hom equivalence becomes the actual hom-set equivalence for ModuleCat. -/
def homEquiv (X : ModuleCat.{max u v w} k) (Y : ModuleCat.{max u v w} E) :
    ((ModuleCat.algebraScalarExtension k E).obj X ⟶ Y) ≃
      (X ⟶ (ModuleCat.restrictScalars (algebraMap k E)).obj Y) where
  toFun f := ModuleCat.ofHom (TensorProduct.algebraTensorHomEquiv k E X Y f.hom)
  invFun g := ModuleCat.ofHom ((TensorProduct.algebraTensorHomEquiv k E X Y).symm g.hom)
  left_inv f := by
    apply ModuleCat.hom_ext
    exact (TensorProduct.algebraTensorHomEquiv k E X Y).symm_apply_apply f.hom
  right_inv g := by
    apply ModuleCat.hom_ext
    exact (TensorProduct.algebraTensorHomEquiv k E X Y).apply_symm_apply g.hom

/-- The actual categorical hom equivalence evaluates on the original unit tensor. -/
@[simp]
theorem homEquiv_apply (X : ModuleCat.{max u v w} k) (Y : ModuleCat.{max u v w} E)
    (f : (ModuleCat.algebraScalarExtension k E).obj X ⟶ Y) (x : X) :
    homEquiv k E X Y f x = f ((1 : E) ⊗ₜ[k] x) := rfl

/-- The actual inverse hom equivalence uses the original target scalar action. -/
@[simp]
theorem homEquiv_symm_tmul (X : ModuleCat.{max u v w} k)
    (Y : ModuleCat.{max u v w} E)
    (g : X ⟶ (ModuleCat.restrictScalars (algebraMap k E)).obj Y) (e : E) (x : X) :
    (homEquiv k E X Y).symm g (e ⊗ₜ[k] x) = e • g x := rfl

/-- Precomposition is native base change of the original coefficient map. -/
theorem homEquiv_naturality_left_symm
    {X' X : ModuleCat.{max u v w} k} {Y : ModuleCat.{max u v w} E}
    (f : X' ⟶ X) (g : X ⟶ (ModuleCat.restrictScalars (algebraMap k E)).obj Y) :
    (homEquiv k E X' Y).symm (f ≫ g) =
      (ModuleCat.algebraScalarExtension k E).map f ≫ (homEquiv k E X Y).symm g := by
  apply ModuleCat.hom_ext
  apply TensorProduct.AlgebraTensorModule.ext
  intro e x
  change (homEquiv k E X' Y).symm (f ≫ g) (e ⊗ₜ[k] x) =
    (homEquiv k E X Y).symm g (e ⊗ₜ[k] f x)
  exact (homEquiv_symm_tmul k E X' Y (f ≫ g) e x).trans (by
    change e • g (f x) = (homEquiv k E X Y).symm g (e ⊗ₜ[k] f x)
    exact (homEquiv_symm_tmul k E X Y g e (f x)).symm)

/-- Postcomposition is native restriction of the original target module morphism. -/
theorem homEquiv_naturality_right
    {X : ModuleCat.{max u v w} k} {Y Y' : ModuleCat.{max u v w} E}
    (f : (ModuleCat.algebraScalarExtension k E).obj X ⟶ Y) (g : Y ⟶ Y') :
    homEquiv k E X Y' (f ≫ g) =
      homEquiv k E X Y f ≫ (ModuleCat.restrictScalars (algebraMap k E)).map g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change homEquiv k E X Y' (f ≫ g) x =
    (ModuleCat.restrictScalars (algebraMap k E)).map g (homEquiv k E X Y f x)
  exact (homEquiv_apply k E X Y' (f ≫ g) x).trans (by
    change g (f ((1 : E) ⊗ₜ[k] x)) =
      (ModuleCat.restrictScalars (algebraMap k E)).map g (homEquiv k E X Y f x)
    exact (congrArg (fun y : Y => g y) (homEquiv_apply k E X Y f x).symm).trans
      (ModuleCat.restrictScalars.map_apply (algebraMap k E) g _).symm)

end ModuleCat.AlgebraScalarExtension

namespace ModuleCat

universe u v w

variable (k : Type u) [CommRing k] (E : Type v) [Ring E] [Algebra k E]

/-- Actual extension to an arbitrary algebra is left adjoint to native restriction of scalars. -/
def algebraScalarExtensionRestrictAdj :
    algebraScalarExtension.{u, v, w} k E ⊣ restrictScalars (algebraMap k E) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := AlgebraScalarExtension.homEquiv k E
      homEquiv_naturality_left_symm := AlgebraScalarExtension.homEquiv_naturality_left_symm k E
      homEquiv_naturality_right := AlgebraScalarExtension.homEquiv_naturality_right k E }

/-- The constructed adjunction supplies the native left-adjoint capability. -/
instance algebraScalarExtension_isLeftAdjoint :
    (algebraScalarExtension.{u, v, w} k E).IsLeftAdjoint where
  exists_rightAdjoint :=
    ⟨restrictScalars (algebraMap k E), ⟨algebraScalarExtensionRestrictAdj k E⟩⟩

/-- The actual unit sends the original coefficient element to its unit tensor. -/
@[simp]
theorem algebraScalarExtensionRestrictAdj_unit_apply (X : ModuleCat.{max u v w} k) (x : X) :
    (algebraScalarExtensionRestrictAdj k E).unit.app X x = (1 : E) ⊗ₜ[k] x := rfl

/-- The actual counit is the original target module action on a pure scalar tensor. -/
@[simp]
theorem algebraScalarExtensionRestrictAdj_counit_tmul (Y : ModuleCat.{max u v w} E)
    (e : E) (y : Y) :
    (algebraScalarExtensionRestrictAdj k E).counit.app Y
      (e ⊗ₜ[k] (show (restrictScalars (algebraMap k E)).obj Y from y)) = e • y := rfl

end ModuleCat
