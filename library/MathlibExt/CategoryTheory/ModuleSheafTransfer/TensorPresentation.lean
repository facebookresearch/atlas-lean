/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.SectionMaps
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal

/-!
# The sectionwise universal property of sheaf tensors

Natural bilinear operations on sections extend uniquely across the presheaf tensor product and
sheafification.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.RingSheafModuleTensors
open scoped TensorProduct
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage.Tensor
open SheafOfModules.InverseImage
universe v
variable {C : Type 1} [Category.{v} C] [UnivLE.{max 1 v, 1}] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
      (S : Sheaf J CommRingCat.{1})
  (M N : Modules S)
attribute [local instance] SectionMaps.sectionModule SectionMaps.sectionRing

/-- The type-valued sheaf of sections of a module. -/
abbrev car (M : Modules S) : Sheaf J (Type 1) :=
  (sheafCompose J (CategoryTheory.forget AddCommGrpCat.{1})).obj ((SheafOfModules.toSheaf
    (moduleRing S)).obj M)

/-- The presheaf tensor product before module sheafification. -/
abbrev raw := PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := S.obj) M.val N.val
/-- The module sheafification adjunction over the fixed commutative ring sheaf. -/
abbrev adj := PresheafOfModules.sheafificationAdjunction (R := moduleRing S) (𝟙 (moduleRing S).obj)

/-- The bilinear map taking two sections to the corresponding generator of the sheaf tensor
product. -/
def bilin (U : Cᵒᵖ) : M.val.obj U →ₗ[S.obj.obj U] N.val.obj U →ₗ[S.obj.obj U]
    (tensor S M N).val.obj U :=
  (TensorProduct.mk (S.obj.obj U) (M.val.obj U) (N.val.obj U)).compr₂
    (((adj S).unit.app (raw S M N)).app U).hom

/-- The natural map pairing two families of sections into pure tensor generators. -/
def gen : car S M ⊗ car S N ⟶ car S (tensor S M N) := ObjectProperty.homMk
  { app U := ↾fun x => generator S M N U x.1 x.2
    naturality {U _V} f := ConcreteCategory.hom_ext _ _ fun x =>
      PresheafOfModules.naturality_apply ((adj S).unit.app (raw S M N)) f
          (x.1 ⊗ₜ[S.obj.obj U] x.2) }

variable (T : Modules S) (b : car S M ⊗ car S N ⟶ car S T)
  (β : ∀ U, M.val.obj U →ₗ[S.obj.obj U] N.val.obj U →ₗ[S.obj.obj U] T.val.obj U)
  (hβ : ∀ U m n, β U m n = b.hom.app U (m, n))

/-- The map on the presheaf tensor determined by a natural sectionwise bilinear operation. -/
def rawLift : raw S M N ⟶ T.val where
  app U := ModuleCat.ofHom (TensorProduct.lift (β U))
  naturality {U V} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext (R := S.obj.obj U) (M₁ := M.val.obj U) (M₂
        := N.val.obj U)
    intro m n
    change β V (M.val.map f m) (N.val.map f n) = T.val.map f (β U m n)
    have eqn := congrArg (fun k : (M.val.obj U × N.val.obj U : Type 1) ⟶
      (show Type 1 from T.val.obj V) => k (m, n)) (b.hom.naturality f)
    exact (hβ V _ _).trans (eqn.trans (congrArg (T.val.map f) (hβ U m n).symm))

/-- The map from the sheaf tensor product determined by the given bilinear operation. -/
def desc : tensor S M N ⟶ T := ((adj S).homEquiv (raw S M N) T).symm (rawLift S M N T b β hβ)

/-- On a pure tensor the descended map takes the value of the original operation. -/
theorem desc_gen (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    ((desc S M N T b β hβ).val.app U).hom (generator S M N U m n) = b.hom.app U (m, n) := by
  let f := rawLift S M N T b β hβ
  have h := ((adj S).homEquiv_unit (raw S M N) T ((desc S M N T b β hβ))).symm.trans
    (((adj S).homEquiv (raw S M N) T).apply_symm_apply f)
  exact (congrArg (fun k : raw S M N ⟶ _ => (k.app U).hom (m ⊗ₜ[S.obj.obj U] n)) h).trans (hβ U m n)

/-- Two linear maps from a sheaf tensor agree if they agree on all local pure tensors. -/
theorem hom_ext (a b : tensor S M N ⟶ T) (hab : ∀ U (x : M.val.obj U) (y : N.val.obj U),
    (a.val.app U).hom (generator S M N U x y) = (b.val.app U).hom (generator S M N U x y)) : a = b
        := by
  apply ((adj S).homEquiv (raw S M N) T).injective
  refine ((adj S).homEquiv_unit (raw S M N) T a).trans (Eq.trans ?_
    ((adj S).homEquiv_unit (raw S M N) T b).symm)
  exact PresheafOfModules.hom_ext fun U => ModuleCat.MonoidalCategory.tensor_ext (R := S.obj.obj U)
    (M₁ := M.val.obj U) (M₂ := N.val.obj U) (hab U)

end SheafOfModules.InverseImage.Tensor
