/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.GeneratorCriterion
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.TuplePairs
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ExteriorTransfer

/-!
# The sectionwise universal property of exterior powers

A family of alternating multilinear maps on section modules compatible with restriction extends
uniquely to a morphism from the sheaf exterior power. Its value on each local wedge is the value
of the given alternating map.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open MathlibExt.CategoryTheory.RingSheafModuleTensors
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage.Exterior

universe v
open SheafOfModules.InverseImage
variable {C : Type 1} [Category.{v} C] [UnivLE.{max 1 v, 1}] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
      (S : Sheaf J CommRingCat.{1})
  (M : Modules S) (n : ℕ)
attribute [local instance] SectionMaps.sectionModule SectionMaps.sectionRing

/-- The presheaf of exterior powers of the section modules. -/
abbrev raw := PresheafOfModules.extPow.{_, _, 1, 0} (O := S.obj) n M.val

/-- The alternating map sending a tuple to its wedge followed by the sheafification unit. -/
def alt (U : Cᵒᵖ) : (M.val.obj U) [⋀^Fin n]→ₗ[S.obj.obj U] (exterior S M n).val.obj U :=
  (exteriorUnit S M n U).compAlternatingMap (exteriorPower.ιMulti _ n)

/-- The natural operation taking a tuple to its wedge in the exterior sheaf. -/
def gen : Tuples.vec (Tensor.car S M) n ⟶ Tensor.car S (exterior S M n) := ObjectProperty.homMk
  { app U := ↾fun v => (alt S M n U) v
    naturality {U _V} f := by
      apply ConcreteCategory.hom_ext
      intro v
      let η := (Tensor.adj S).unit.app (raw S M n)
      exact (congrArg (η.app _) (PresheafOfModules.extPow_map_ιMulti.{_, _, 1, 0} n M.val f
          v).symm).trans
        (PresheafOfModules.naturality_apply η f (exteriorPower.ιMulti _ n v)) }

variable (T : Modules S) (b : Tuples.vec (Tensor.car S M) n ⟶ Tensor.car S T)
  (β : ∀ U, (M.val.obj U) [⋀^Fin n]→ₗ[S.obj.obj U] T.val.obj U) (hβ : ∀ U v, β U v = b.hom.app U v)

/-- The map from the exterior presheaf induced by a natural alternating operation. -/
def rawLift : raw S M n ⟶ T.val where
  app U := by
    let R := (moduleRing S).obj.obj U
    let X : ModuleCat.{1} R := (raw S M n).obj U
    let f := exteriorPower.alternatingMapLinearEquiv (R := S.obj.obj U) (β U)
    exact ModuleCat.ofHom (R := R) (X := X) (Y := T.val.obj U) f
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply ExteriorAlgebra.powMapₛₗ_ext (R := S.obj.obj U) (S := S.obj.obj U)
    intro v
    let l := fun X => exteriorPower.alternatingMapLinearEquiv (β X)
    change l V ((raw S M n).map f (exteriorPower.ιMulti _ n v)) = T.val.map f (l U
        (exteriorPower.ιMulti _ n v))
    refine (congrArg (l V) (PresheafOfModules.extPow_map_ιMulti.{_, _, 1, 0} n M.val f v)).trans ?_
    refine (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (β V) _).trans ((hβ V _).trans ?_)
    have eqn := congrArg (fun k : (Fin n → M.val.obj U : Type 1) ⟶ (show Type 1 from T.val.obj V)
        => k v)
      (b.hom.naturality f)
    exact eqn.trans (congrArg (T.val.map f) ((hβ U v).symm.trans
      (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (β U) v).symm))

/-- The map out of the exterior sheaf associated to the given alternating operation. -/
def desc : exterior S M n ⟶ T := ((Tensor.adj S).homEquiv (raw S M n) T).symm
    (rawLift S M n T b β hβ)

/-- On a wedge of sections the descended map agrees with the alternating operation. -/
theorem desc_gen (U : Cᵒᵖ) (v : Fin n → M.val.obj U) :
    ((desc S M n T b β hβ).val.app U).hom ((gen S M n).hom.app U v) = b.hom.app U v := by
  let f := rawLift S M n T b β hβ
  have h := ((Tensor.adj S).homEquiv_unit (raw S M n) T (desc S M n T b β hβ)).symm.trans
    (((Tensor.adj S).homEquiv (raw S M n) T).apply_symm_apply f)
  exact (congrArg (fun k : raw S M n ⟶ _ => (k.app U).hom (exteriorPower.ιMulti _ n v)) h).trans
    ((exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (β U) v).trans (hβ U v))

/-- Local wedges of finite tuples determine all maps out of the exterior sheaf. -/
def generators : Generators S (exterior S M n) (Tuples.vec (Tensor.car S M) n) where
  gen := gen S M n
  ext {T} a b h := by
    apply ((Tensor.adj S).homEquiv (raw S M n) T).injective
    refine ((Tensor.adj S).homEquiv_unit (raw S M n) T a).trans (Eq.trans ?_
      ((Tensor.adj S).homEquiv_unit (raw S M n) T b).symm)
    exact PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
      (ExteriorAlgebra.powMapₛₗ_ext (R := S.obj.obj U) (S := S.obj.obj U) (h U))

end SheafOfModules.InverseImage.Exterior
