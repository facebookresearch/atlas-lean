/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
-- Formalization developed with automated proof assistants; original Git history retained.
module
public import MathlibExt.AlgebraicGeometry.Sites.FieldInvariantSkyscraperInverseSheaf
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Adjunction.Additive

/-! # The same geometric stalk and invariant inverse sheaf

The original field, chosen separable closure and both fixed common-universe functors
are retained. The point/skyscraper transpose is restricted using the actual invariant
cone. The unit and counit will retain their original germ and evaluation coordinates.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u w
namespace AlgebraicGeometry.Scheme.DerivedSections
attribute [local instance] IsSepClosure.sep_closed
variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]

/-- Compatibility with the original field instance name, using the canonical Hom addition. -/
@[nolint defsWithUnderscore] -- preserve the original public compatibility name
abbrev fieldDiscreteAbelianAction_preadditive :
    Preadditive (DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :=
  DiscreteAbelianAction.instPreadditive.{u, max u w} (G := Gal(Ω/k))

/-- The SAME literal inverse maps are additive on every actual module Hom group. -/
instance fieldInvariantSkyscraperInverseSheaf_additive :
    (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).Additive where
  map_add := by
    intro M N f g
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro h
    apply MulActionHom.ext
    intro z
    rfl

/-- The ordinary transpose is the original point/skyscraper adjunction on the SAME groups. -/
abbrev fieldStalkSkyscraperHomEquiv
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    ((smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).obj Q ⟶
      (fieldModuleAbAction.{u, w} k Ω M).V) ≃
        (Q ⟶ fieldSkyscraper.{u, w} k Ω M) :=
  (smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).skyscraperSheafAdjunction.homEquiv
    Q ((fieldModuleAbAction.{u, w} k Ω M).V)

/-- Transposition of the SAME diagonal is the actual inverse stalk action and module action. -/
theorem fieldStalkSkyscraperHomEquiv_symm_diagonal
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
    (h : Q ⟶ fieldSkyscraper.{u, w} k Ω M) (g : Gal(Ω/k)) :
    (fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M).symm
        (h ≫ fieldSkyscraperDiagonalMap.{u, w} k Ω M g) =
      (fieldGaloisStalkMap.{u, w} k Ω g⁻¹).app Q ≫
        (fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M).symm h ≫
          ((fieldModuleAbAction.{u, w} k Ω M).ρ g).asHom := by
  have hm
      (L : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w} ⥤
        AddCommGrpCat.{max u w})
      (R : AddCommGrpCat.{max u w} ⥤
        Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
      (adj : L ⊣ R) (α : L ⟶ L)
      (X : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
      (Y : AddCommGrpCat.{max u w}) (b : Y ⟶ Y) (a : X ⟶ R.obj Y) :
      (adj.homEquiv X Y).symm
          (a ≫ (conjugateEquiv adj adj α).app Y ≫ R.map b) =
        α.app X ≫ (adj.homEquiv X Y).symm a ≫ b := by
    rw [← Category.assoc, adj.homEquiv_naturality_right_symm, adj.homEquiv_counit,
      Functor.map_comp, Category.assoc (L.map a), conjugateEquiv_counit, α.naturality_assoc,
      ← adj.homEquiv_counit, Category.assoc]
  let Φ := smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)
  exact hm (Φ.sheafFiber (A := AddCommGrpCat.{max u w}))
    (Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{max u w}))
    (Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w}))
    (fieldGaloisStalkMap.{u, w} k Ω g⁻¹) Q
    ((fieldModuleAbAction.{u, w} k Ω M).V)
    ((fieldModuleAbAction.{u, w} k Ω M).ρ g).asHom h

/-- The exact ordinary stalk-arrow equivariance condition on the SAME source and target action. -/
def FieldEquivariantStalkAbHom
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
    (f : (smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).obj Q ⟶
      (fieldModuleAbAction.{u, w} k Ω M).V) : Prop :=
  ∀ g : Gal(Ω/k), (fieldGaloisStalkMap.{u, w} k Ω g).app Q ≫ f =
    f ≫ ((fieldModuleAbAction.{u, w} k Ω M).ρ g).asHom

/-- The exact invariant-cone condition, using the constructed inverse-index diagonal. -/
def FieldInvariantSkyscraperHom
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
    (h : Q ⟶ fieldSkyscraper.{u, w} k Ω M) : Prop :=
  ∀ g : Gal(Ω/k), h ≫ fieldSkyscraperDiagonalMap.{u, w} k Ω M g = h

/-- Equivariance of the original stalk arrow is exactly actual diagonal invariance. -/
theorem fieldStalkSkyscraperHomEquiv_invariant_iff
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
    (h : Q ⟶ fieldSkyscraper.{u, w} k Ω M) :
    FieldInvariantSkyscraperHom.{u, w} k Ω Q M h ↔
      FieldEquivariantStalkAbHom.{u, w} k Ω Q M
        ((fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M).symm h) := by
  let e := fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M
  have hi (g : Gal(Ω/k)) :
      ((fieldModuleAbAction.{u, w} k Ω M).ρ g⁻¹).asHom ≫
        ((fieldModuleAbAction.{u, w} k Ω M).ρ g).asHom = 𝟙 _ := by
    simp [← End.mul_asHom, ← map_mul]
  have hd := fieldStalkSkyscraperHomEquiv_symm_diagonal.{u, w} k Ω Q M h
  constructor
  · intro hh g
    have hx := (hd g⁻¹).symm.trans (congrArg e.symm (hh g⁻¹))
    rw [inv_inv] at hx
    refine Eq.trans ?_ (congrArg (fun t => t ≫ _) hx)
    simp only [Category.assoc, hi, Category.comp_id]
  · intro hf g
    apply e.symm.injective
    rw [hd, reassoc_of% (hf g⁻¹), hi, Category.comp_id]


/-- Every actual module arrow has its SAME original additive stalk arrow. -/
abbrev fieldEquivariantStalkUnderlyingMap
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) :
    (smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).obj Q ⟶
      (fieldModuleAbAction.{u, w} k Ω M).V :=
  (DiscreteAbelianAction.forget Gal(Ω/k)).map f

/-- The module condition is the original stalk action, with no supplied equivariance data. -/
theorem fieldEquivariantStalkUnderlyingMap_comm
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) (g : Gal(Ω/k)) :
    (fieldGaloisStalkMap.{u, w} k Ω g).app Q ≫
        fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f =
      fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f ≫
        ((fieldModuleAbAction.{u, w} k Ω M).ρ g).asHom := by
  have ha : ((fieldModuleAbAction.{u, w} k Ω
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q)).ρ g).asHom =
    (fieldGaloisStalkMap.{u, w} k Ω g).app Q := by
    ext x
    exact fieldGeometricStalkGaloisObject_action.{u, w} k Ω Q g x
  have hc := (fieldModuleAbActionMap.{u, w} k Ω f).comm g
  exact (congrArg (fun a => a ≫ fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f) ha.symm).trans hc

/-- The original point adjoint of every actual module arrow is genuinely invariant. -/
theorem fieldEquivariantStalkTranspose_invariant
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) :
    FieldInvariantSkyscraperHom.{u, w} k Ω Q M
      (fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M
        (fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f)) := by
  apply (fieldStalkSkyscraperHomEquiv_invariant_iff.{u, w} k Ω Q M _).mpr
  intro g
  simpa only [Equiv.symm_apply_apply] using
    fieldEquivariantStalkUnderlyingMap_comm.{u, w} k Ω f g

/-- The SAME original adjoint sections form an actual cone, derived from the module arrow. -/
def fieldEquivariantStalkHomCone
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) :
    Cone (fieldSkyscraperInvariantDiagram.{u, w} k Ω M) where
  pt := Q
  π := {
    app := fun _ => fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M
      (fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f)
    naturality := fun _ _ g => by
      change _ = _ ≫ fieldSkyscraperDiagonalMap.{u, w} k Ω M g
      exact (fieldEquivariantStalkTranspose_invariant.{u, w} k Ω f g).symm }

/-- The actual invariant limit gives the original sheaf arrow into the SAME literal R(M). -/
def fieldEquivariantStalkToInverse
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) :
    Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M :=
  (fieldInvariantSkyscraperSheafIsLimit.{u, w} k Ω M).lift
    (fieldEquivariantStalkHomCone.{u, w} k Ω f)

/-- The factorization retains the SAME ordinary point/skyscraper adjoint. -/
theorem fieldEquivariantStalkToInverse_fac
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) :
    fieldEquivariantStalkToInverse.{u, w} k Ω f ≫
        (fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k)) =
      fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M
        (fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f) :=
  (fieldInvariantSkyscraperSheafIsLimit.{u, w} k Ω M).fac _ _

/-- Every sheaf arrow into R(M) gives the original ordinary stalk arrow by the SAME inclusion. -/
abbrev fieldEquivariantStalkFromInversePlain
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) :
    (smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).obj Q ⟶
      (fieldModuleAbAction.{u, w} k Ω M).V :=
  (fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M).symm
    (h ≫ (fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k)))

/-- The ordinary arrow obtained from the SAME invariant inclusion is actually equivariant. -/
theorem fieldEquivariantStalkFromInversePlain_comm
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) (g : Gal(Ω/k)) :
    (fieldGaloisStalkMap.{u, w} k Ω g).app Q ≫
        fieldEquivariantStalkFromInversePlain.{u, w} k Ω h =
      fieldEquivariantStalkFromInversePlain.{u, w} k Ω h ≫
        ((fieldModuleAbAction.{u, w} k Ω M).ρ g).asHom := by
  apply (fieldStalkSkyscraperHomEquiv_invariant_iff.{u, w} k Ω Q M _).mp
  intro a
  let i := (fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k))
  have hi := (fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).w
    (j := SingleObj.star Gal(Ω/k)) (j' := SingleObj.star Gal(Ω/k)) a
  change i ≫ fieldSkyscraperDiagonalMap.{u, w} k Ω M a = i at hi
  exact (Category.assoc h i _).trans (congrArg (fun t => h ≫ t) hi)

/-- Package the same original equivariant additive stalk arrow
with its stored integer structures. -/
def fieldEquivariantStalkFromInverse
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) :
    (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M := by
  let T := (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q
  let a : DiscreteAbelianAction.underlying T →+ DiscreteAbelianAction.underlying M :=
    (fieldEquivariantStalkFromInversePlain.{u, w} k Ω h).hom
  refine DiscreteAbelianAction.ofAddHom { __ := a, map_smul' := ?_ }
  intro g x
  change a (g • x) = g • a x
  have hg : g • x = (fieldGaloisStalkMap.{u, w} k Ω g).app Q x :=
    (DiscreteAbelianAction.smul_def T g x).trans
      (fieldGeometricStalkGaloisObject_action.{u, w} k Ω Q g x)
  have ha : a ((fieldGaloisStalkMap.{u, w} k Ω g).app Q x) =
      ((fieldModuleAbAction.{u, w} k Ω M).ρ g).asHom (a x) :=
    ConcreteCategory.congr_hom (fieldEquivariantStalkFromInversePlain_comm.{u, w} k Ω h g) x
  have hm : g • a x = ((fieldModuleAbAction.{u, w} k Ω M).ρ g).asHom (a x) :=
    DiscreteAbelianAction.smul_def M g (a x)
  exact (congrArg a hg).trans (ha.trans hm.symm)

/-- Forgetting retains exactly the original ordinary arrow. -/
theorem fieldEquivariantStalkFromInverse_underlying
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) :
    fieldEquivariantStalkUnderlyingMap.{u, w} k Ω
        (fieldEquivariantStalkFromInverse.{u, w} k Ω h) =
      fieldEquivariantStalkFromInversePlain.{u, w} k Ω h := by
  apply AddCommGrpCat.hom_ext
  change ((DiscreteAbelianAction.forget Gal(Ω/k)).map
    (fieldEquivariantStalkFromInverse.{u, w} k Ω h)).hom =
      (fieldEquivariantStalkFromInversePlain.{u, w} k Ω h).hom
  unfold fieldEquivariantStalkFromInverse
  exact (DiscreteAbelianAction.forget_map _).trans
    (DiscreteAbelianAction.homToAdd_ofAddHom _)

/-- The actual invariant factorization followed by the original transpose is the original arrow. -/
theorem fieldEquivariantStalkFromInverse_toInverse
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) :
    fieldEquivariantStalkFromInverse.{u, w} k Ω
      (fieldEquivariantStalkToInverse.{u, w} k Ω f) = f := by
  apply (DiscreteAbelianAction.forget Gal(Ω/k)).map_injective
  let e := fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M
  exact (fieldEquivariantStalkFromInverse_underlying.{u, w} k Ω _).trans
    ((congrArg e.symm (fieldEquivariantStalkToInverse_fac.{u, w} k Ω f)).trans
      (e.symm_apply_apply _))

/-- The actual limiting cone uniquely recovers every original sheaf arrow. -/
theorem fieldEquivariantStalkToInverse_fromInverse
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) :
    fieldEquivariantStalkToInverse.{u, w} k Ω
      (fieldEquivariantStalkFromInverse.{u, w} k Ω h) = h := by
  let e := fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M
  apply (fieldInvariantSkyscraperSheafIsLimit.{u, w} k Ω M).hom_ext
  intro j
  cases j
  exact (fieldEquivariantStalkToInverse_fac.{u, w} k Ω _).trans
    ((congrArg e (fieldEquivariantStalkFromInverse_underlying.{u, w} k Ω h)).trans
      (e.apply_symm_apply _))

/-- The genuine restricted Hom equivalence belongs to the SAME actual T and R. -/
def fieldEquivariantStalkHomEquiv
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) ≃
      (Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) where
  toFun := fieldEquivariantStalkToInverse.{u, w} k Ω
  invFun := fieldEquivariantStalkFromInverse.{u, w} k Ω
  left_inv := fieldEquivariantStalkFromInverse_toInverse.{u, w} k Ω
  right_inv := fieldEquivariantStalkToInverse_fromInverse.{u, w} k Ω


/-- The inverse Hom map is natural for EVERY original sheaf arrow. -/
theorem fieldEquivariantStalkFromInverse_naturality_left
    {Q Q' : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (τ : Q' ⟶ Q) (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) :
    fieldEquivariantStalkFromInverse.{u, w} k Ω (τ ≫ h) =
      (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map τ ≫
        fieldEquivariantStalkFromInverse.{u, w} k Ω h := by
  let F := DiscreteAbelianAction.forget Gal(Ω/k)
  apply F.map_injective
  let i := (fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k))
  let Φ := smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)
  refine (fieldEquivariantStalkFromInverse_underlying.{u, w} k Ω (τ ≫ h)).trans
    ((Φ.skyscraperSheafAdjunction.homEquiv_naturality_left_symm τ (h ≫ i)).trans ?_)
  exact (congrArg (fun a => Φ.sheafFiber.map τ ≫ a)
    (fieldEquivariantStalkFromInverse_underlying.{u, w} k Ω h)).symm.trans
    (F.map_comp ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map τ) _).symm

/-- The direct Hom map is natural for EVERY original equivariant module arrow. -/
theorem fieldEquivariantStalkToInverse_naturality_right
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M N : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) (t : M ⟶ N) :
    fieldEquivariantStalkToInverse.{u, w} k Ω (f ≫ t) =
      fieldEquivariantStalkToInverse.{u, w} k Ω f ≫
        (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map t := by
  apply (fieldInvariantSkyscraperSheafIsLimit.{u, w} k Ω N).hom_ext
  intro j
  cases j
  let Φ := smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)
  let a := fieldEquivariantStalkToInverse.{u, w} k Ω f
  let iM := (fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k))
  let iN := (fieldInvariantSkyscraperSheafCone.{u, w} k Ω N).π.app (SingleObj.star Gal(Ω/k))
  let b := (fieldModuleAbActionMap.{u, w} k Ω t).hom
  have hl := (fieldEquivariantStalkToInverse_fac.{u, w} k Ω (f ≫ t)).trans
    (Φ.skyscraperSheafAdjunction.homEquiv_naturality_right
      (fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f) b)
  have hi := fieldInvariantSkyscraperInclusion_naturality.{u, w} k Ω t
  have hr := (Category.assoc a _ iN).trans
    ((congrArg (fun q => a ≫ q) hi).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (fun q => q ≫ Φ.skyscraperSheafFunctor.map b)
        (fieldEquivariantStalkToInverse_fac.{u, w} k Ω f))))
  exact hl.trans hr.symm

/-- The genuine Hom correspondence has both naturality laws on the fixed functors. -/
def fieldEquivariantStalkAdjunctionCore :
    Adjunction.CoreHomEquiv (fieldGeometricStalkGaloisFunctor.{u, w} k Ω)
      (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω) where
  homEquiv := fieldEquivariantStalkHomEquiv.{u, w} k Ω
  homEquiv_naturality_left_symm := fieldEquivariantStalkFromInverse_naturality_left.{u, w} k Ω
  homEquiv_naturality_right := fieldEquivariantStalkToInverse_naturality_right.{u, w} k Ω

/-- The actual adjunction is constructed from that correspondence, not supplied as a premise. -/
def fieldEquivariantStalkAdjunction :
    fieldGeometricStalkGaloisFunctor.{u, w} k Ω ⊣
      fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω :=
  Adjunction.mkOfHomEquiv (fieldEquivariantStalkAdjunctionCore.{u, w} k Ω)

/-- Its Hom equivalence is exactly the original invariant-cone factorization family. -/
theorem fieldEquivariantStalkAdjunction_homEquiv
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    (fieldEquivariantStalkAdjunction.{u, w} k Ω).homEquiv Q M =
      fieldEquivariantStalkHomEquiv.{u, w} k Ω Q M :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv
    (fieldEquivariantStalkAdjunctionCore.{u, w} k Ω)) Q) M

/-- Additivity of the SAME original stalk functor is derived from its actual adjunction. -/
instance fieldGeometricStalkGaloisFunctor_additive :
    (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).Additive :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).left_adjoint_additive

/-- The required additive Hom equivalence is the stock additive upgrade of the SAME adjunction. -/
abbrev fieldEquivariantStalkHomAddEquiv
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) ≃+
      (Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).homAddEquiv Q M

/-- The additive upgrade retains the SAME actual forward and inverse Hom maps. -/
theorem fieldEquivariantStalkHomAddEquiv_toEquiv
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).toEquiv =
      fieldEquivariantStalkHomEquiv.{u, w} k Ω Q M :=
  fieldEquivariantStalkAdjunction_homEquiv.{u, w} k Ω Q M

/-- The unit is the one belonging to the fixed constructed T and R. -/
abbrev fieldEquivariantStalkUnit :
    𝟭 (Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}) ⟶
      fieldGeometricStalkGaloisFunctor.{u, w} k Ω ⋙
        fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).unit

/-- The counit is the one belonging to those SAME fixed functors. -/
abbrev fieldEquivariantStalkCounit :
    fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω ⋙
      fieldGeometricStalkGaloisFunctor.{u, w} k Ω ⟶
        𝟭 (DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).counit

/-- The unit is the SAME original invariant Hom adjoint of the original identity arrow. -/
theorem fieldEquivariantStalkUnit_toInverse_id
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}) :
    (fieldEquivariantStalkUnit.{u, w} k Ω).app Q =
      fieldEquivariantStalkToInverse.{u, w} k Ω
        (𝟙 ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q)) :=
  ((fieldEquivariantStalkAdjunction.{u, w} k Ω).homEquiv_id Q).symm.trans
    (congrArg (fun e => e (𝟙 _)) (fieldEquivariantStalkAdjunction_homEquiv.{u, w} k Ω Q _))

/-- The actual unit is the original stock point unit after the SAME invariant inclusion. -/
theorem fieldEquivariantStalkUnit_inclusion
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}) :
    (fieldEquivariantStalkUnit.{u, w} k Ω).app Q ≫
      (fieldInvariantSkyscraperSheafCone.{u, w} k Ω
        ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q)).π.app
          (SingleObj.star Gal(Ω/k)) =
    fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q) (𝟙 _) := by
  rw [fieldEquivariantStalkUnit_toInverse_id]
  exact fieldEquivariantStalkToInverse_fac.{u, w} k Ω _

/-- The actual counit is the original point counit on the SAME invariant inclusion. -/
theorem fieldEquivariantStalkCounit_underlying
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    (DiscreteAbelianAction.forget Gal(Ω/k)).map
        ((fieldEquivariantStalkCounit.{u, w} k Ω).app M) =
      (smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).map
        ((fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k))) ≫
      (smallEtaleGeometricPointCommon.{u, w}
        (Spec.algebraMap k Ω)).skyscraperSheafAdjunction.counit.app
        ((fieldModuleAbAction.{u, w} k Ω M).V) := by
  let R := fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω
  let Φ := smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)
  have hc : (fieldEquivariantStalkCounit.{u, w} k Ω).app M =
      fieldEquivariantStalkFromInverse.{u, w} k Ω (𝟙 (R.obj M)) :=
    ((fieldEquivariantStalkAdjunction.{u, w} k Ω).homEquiv_symm_id M).symm.trans
      (congrArg (fun e => e.symm (𝟙 _))
        (fieldEquivariantStalkAdjunction_homEquiv.{u, w} k Ω (R.obj M) M))
  rw [hc]
  refine (fieldEquivariantStalkFromInverse_underlying.{u, w} k Ω (𝟙 (R.obj M))).trans ?_
  exact (congrArg _ (Category.id_comp _)).trans
    (Φ.skyscraperSheafAdjunction.homEquiv_symm_apply _ _ _)


/-- Every actual Hom adjoint has the original point germ as its original section coordinate. -/
theorem fieldEquivariantStalkToInverse_germ_map
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M)
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U) :
    (fieldEquivariantStalkToInverse.{u, w} k Ω f).hom.app (op U) ≫
        AddCommGrpCat.ofHom (fieldEquivariantFunctionEvaluation.{u, w} k Ω M U z) =
      (smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber
        U (ULift.up z) Q.obj ≫ fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f := by
  let Φ := smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)
  let C := (fieldModuleAbAction.{u, w} k Ω M).V
  let a := (fieldEquivariantStalkToInverse.{u, w} k Ω f).hom.app (op U)
  let i := (fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k))
  let b := fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f
  let h := fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M b
  have hi := fieldEquivariantFunctionInclusion_π.{u, w} k Ω M U (ULift.up z)
  have hc := congrArg (fun t => t.hom.app (op U) ≫
    Pi.π (fun _ : Φ.fiber.obj U => C) (ULift.up z))
      (fieldEquivariantStalkToInverse_fac.{u, w} k Ω f)
  have hl := (Category.assoc a (i.hom.app (op U)) _).trans (congrArg (fun t => a ≫ t) hi)
  have hs := Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (F := Q) (M := C) b
  change h.hom = Φ.skyscraperPresheafHomEquiv b at hs
  have hp := (congrArg (fun t => t.app (op U) ≫
      Pi.π (fun _ : Φ.fiber.obj U => C) (ULift.up z)) hs).trans
    (Φ.skyscraperPresheafHomEquiv_app_π b U (ULift.up z))
  exact hl.symm.trans (hc.trans hp)

/-- The same Hom adjoint acts literally by the original module map on each original germ. -/
theorem fieldEquivariantStalkToInverse_germ_apply
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M)
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
    (c : Q.obj.obj (op U)) :
    (show FieldEquivariantFunctions.{u, w} k Ω U M from
      (fieldEquivariantStalkToInverse.{u, w} k Ω f).hom.app (op U) c) z =
    DiscreteAbelianAction.homToAdd f
      ((smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber
        U (ULift.up z) Q.obj c) :=
  congrArg (fun t => t c) (fieldEquivariantStalkToInverse_germ_map.{u, w} k Ω f U z)

/-- The actual original unit component is c ↦ (z ↦ [U,z,c]). -/
theorem fieldEquivariantStalkUnit_germ
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
    (c : Q.obj.obj (op U)) :
    (show FieldEquivariantFunctions.{u, w} k Ω U
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q) from
        ((fieldEquivariantStalkUnit.{u, w} k Ω).app Q).hom.app (op U) c) z =
      (smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber
        U (ULift.up z) Q.obj c := by
  have hu := congrArg (fun h =>
    fieldEquivariantFunctionEvaluation.{u, w} k Ω
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q) U z (h.hom.app (op U) c))
      (fieldEquivariantStalkUnit_toInverse_id.{u, w} k Ω Q)
  exact hu.trans (fieldEquivariantStalkToInverse_germ_apply.{u, w} k Ω (𝟙 _) U z c)

/-- The actual counit has the original invariant-function evaluation as its germ map. -/
theorem fieldEquivariantStalkCounit_germ_map
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U) :
    (smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber U
        (ULift.up z) ((fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M).obj ≫
      (DiscreteAbelianAction.forget Gal(Ω/k)).map
        ((fieldEquivariantStalkCounit.{u, w} k Ω).app M) =
    AddCommGrpCat.ofHom (fieldEquivariantFunctionEvaluation.{u, w} k Ω M U z) := by
  let Φ := smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)
  let i := (fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k))
  rw [fieldEquivariantStalkCounit_underlying]
  refine (Φ.toPresheafFiber_naturality_assoc i.hom U (ULift.up z) _).trans ?_
  exact (congrArg (fun t => i.hom.app (op U) ≫ t)
    (Φ.toPresheafFiber_skyscraperSheafAdjunction_counit _ U (ULift.up z))).trans
      (fieldEquivariantFunctionInclusion_π.{u, w} k Ω M U (ULift.up z))

/-- The actual counit sends the original germ [U,z,h] to the literal value h(z). -/
theorem fieldEquivariantStalkCounit_germ
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
    (h : FieldEquivariantFunctions.{u, w} k Ω U M) :
    DiscreteAbelianAction.homToAdd ((fieldEquivariantStalkCounit.{u, w} k Ω).app M)
      ((smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber U
        (ULift.up z) ((fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M).obj h) = h z :=
  congrArg (fun t => t h) (fieldEquivariantStalkCounit_germ_map.{u, w} k Ω M U z)

/-- Every actual original sheaf map has the natural unit square on the SAME functors. -/
theorem fieldEquivariantStalkUnit_naturality
    {Q Q' : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}} (τ : Q ⟶ Q') :
    τ ≫ (fieldEquivariantStalkUnit.{u, w} k Ω).app Q' =
      (fieldEquivariantStalkUnit.{u, w} k Ω).app Q ≫
        (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map
          ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map τ) :=
  (fieldEquivariantStalkUnit.{u, w} k Ω).naturality τ

/-- Every actual original module map has the natural counit square on those SAME functors. -/
theorem fieldEquivariantStalkCounit_naturality
    {M N : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)} (t : M ⟶ N) :
    (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map
        ((fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map t) ≫
      (fieldEquivariantStalkCounit.{u, w} k Ω).app N =
    (fieldEquivariantStalkCounit.{u, w} k Ω).app M ≫ t :=
  (fieldEquivariantStalkCounit.{u, w} k Ω).naturality t

/-- The first triangle belongs to the SAME actual T, R and original unit/counit. -/
theorem fieldEquivariantStalk_left_triangle
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}) :
    (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map
        ((fieldEquivariantStalkUnit.{u, w} k Ω).app Q) ≫
      (fieldEquivariantStalkCounit.{u, w} k Ω).app
        ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q) = 𝟙 _ :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).left_triangle_components Q

/-- The second triangle belongs to those SAME actual functors and original maps. -/
theorem fieldEquivariantStalk_right_triangle
    (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)) :
    (fieldEquivariantStalkUnit.{u, w} k Ω).app
        ((fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) ≫
      (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map
        ((fieldEquivariantStalkCounit.{u, w} k Ω).app M) = 𝟙 _ :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).right_triangle_components M


/-- The additive Hom equivalence is natural under every original sheaf map. -/
theorem fieldEquivariantStalkHomAddEquiv_naturality_left
    {Q Q' : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (τ : Q' ⟶ Q) (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) :
    fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q' M
        ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map τ ≫ f) =
      τ ≫ fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M f :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).homEquiv_naturality_left τ f

/-- The additive Hom equivalence is natural under every original module map. -/
theorem fieldEquivariantStalkHomAddEquiv_naturality_right
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M N : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) (t : M ⟶ N) :
    fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q N (f ≫ t) =
      fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M f ≫
        (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map t :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).homEquiv_naturality_right f t

/-- Its inverse has the original sheaf-map naturality on the same actual stalks. -/
theorem fieldEquivariantStalkHomAddEquiv_symm_naturality_left
    {Q Q' : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (τ : Q' ⟶ Q) (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) :
    (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q' M).symm (τ ≫ h) =
      (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map τ ≫
        (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).symm h :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).homEquiv_naturality_left_symm τ h

/-- Its inverse has the original module-map naturality on the same actual inverse sheaves. -/
theorem fieldEquivariantStalkHomAddEquiv_symm_naturality_right
    {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
    {M N : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
    (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) (t : M ⟶ N) :
    (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q N).symm
        (h ≫ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map t) =
      (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).symm h ≫ t :=
  (fieldEquivariantStalkAdjunction.{u, w} k Ω).homEquiv_naturality_right_symm h t

/-- The first original-coefficient specialization keeps exactly ONE canonical lift. -/
theorem fieldEquivariantStalkUnit_original_germ
    (F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{w})
    (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
    (c : F.obj.obj (op U)) :
    (show FieldEquivariantFunctions.{u, w} k Ω U
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj
        ((liftCoefficients.{u, w} (Spec (.of k))).obj F)) from
      ((fieldEquivariantStalkUnit.{u, w} k Ω).app
        ((liftCoefficients.{u, w} (Spec (.of k))).obj F)).hom.app (op U) (ULift.up c)) z =
    (smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber U
      (ULift.up z) ((liftCoefficients.{u, w} (Spec (.of k))).obj F).obj (ULift.up c) :=
  fieldEquivariantStalkUnit_germ.{u, w} k Ω
    ((liftCoefficients.{u, w} (Spec (.of k))).obj F) U z (ULift.up c)

/-- The complete fixed additive Hom family retains both inverse and all actual naturality laws. -/
def FieldEquivariantStalkHomLaws : Prop :=
  (∀ (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
      (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)),
    (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).toEquiv =
      fieldEquivariantStalkHomEquiv.{u, w} k Ω Q M) ∧
  (∀ (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
      (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
      (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M),
    (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).symm
      (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M f) = f) ∧
  (∀ (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
      (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
      (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M),
    fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M
      ((fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).symm h) = h) ∧
  (∀ (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
      (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
      (f g : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M),
    fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M (f + g) =
      fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M f +
        fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M g) ∧
  (∀ {Q Q' : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
      {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
      (τ : Q' ⟶ Q) (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M),
    fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q' M
        ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map τ ≫ f) =
      τ ≫ fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M f) ∧
  (∀ {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
      {M N : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
      (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M) (t : M ⟶ N),
    fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q N (f ≫ t) =
      fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M f ≫
        (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map t) ∧
  (∀ {Q Q' : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
      {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
      (τ : Q' ⟶ Q) (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M),
    (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q' M).symm (τ ≫ h) =
      (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map τ ≫
        (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).symm h) ∧
  (∀ {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
      {M N : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
      (h : Q ⟶ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) (t : M ⟶ N),
    (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q N).symm
        (h ≫ (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map t) =
      (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).symm h ≫ t) ∧
  (∀ (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
      (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
      (h : Q ⟶ fieldSkyscraper.{u, w} k Ω M),
    FieldInvariantSkyscraperHom.{u, w} k Ω Q M h ↔
      FieldEquivariantStalkAbHom.{u, w} k Ω Q M
        ((fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M).symm h)) ∧
  (∀ {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
      {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
      (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M),
    fieldEquivariantStalkToInverse.{u, w} k Ω f ≫
        (fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k)) =
      fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q M
        (fieldEquivariantStalkUnderlyingMap.{u, w} k Ω f)) ∧
  ∀ {Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}}
      {M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)}
      (f : (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q ⟶ M)
      (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
      (c : Q.obj.obj (op U)),
    (show FieldEquivariantFunctions.{u, w} k Ω U M from
      (fieldEquivariantStalkToInverse.{u, w} k Ω f).hom.app (op U) c) z =
    DiscreteAbelianAction.homToAdd f
      ((smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber
        U (ULift.up z) Q.obj c)

/-- The SAME actual unit and counit retain every original coordinate, naturality and triangle. -/
def FieldEquivariantStalkUnitCounitLaws : Prop :=
  (fieldEquivariantStalkUnit.{u, w} k Ω = (fieldEquivariantStalkAdjunction.{u, w} k Ω).unit) ∧
  (fieldEquivariantStalkCounit.{u, w} k Ω = (fieldEquivariantStalkAdjunction.{u, w} k Ω).counit) ∧
  (∀ (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w})
      (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
      (c : Q.obj.obj (op U)),
    (show FieldEquivariantFunctions.{u, w} k Ω U
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q) from
        ((fieldEquivariantStalkUnit.{u, w} k Ω).app Q).hom.app (op U) c) z =
      (smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber
        U (ULift.up z) Q.obj c) ∧
  (∀ (M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k))
      (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
      (h : FieldEquivariantFunctions.{u, w} k Ω U M),
    DiscreteAbelianAction.homToAdd ((fieldEquivariantStalkCounit.{u, w} k Ω).app M)
      ((smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber U
        (ULift.up z) ((fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M).obj h) = h z) ∧
  (∀ {Q Q' : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}} (τ : Q ⟶ Q'),
    τ ≫ (fieldEquivariantStalkUnit.{u, w} k Ω).app Q' =
      (fieldEquivariantStalkUnit.{u, w} k Ω).app Q ≫
        (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map
          ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map τ)) ∧
  (∀ {M N : DiscreteAbelianAction.{u, max u w} Gal(Ω/k)} (t : M ⟶ N),
    (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map
        ((fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map t) ≫
      (fieldEquivariantStalkCounit.{u, w} k Ω).app N =
    (fieldEquivariantStalkCounit.{u, w} k Ω).app M ≫ t) ∧
  (∀ Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w},
    (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).map
        ((fieldEquivariantStalkUnit.{u, w} k Ω).app Q) ≫
      (fieldEquivariantStalkCounit.{u, w} k Ω).app
        ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q) = 𝟙 _) ∧
  (∀ M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k),
    (fieldEquivariantStalkUnit.{u, w} k Ω).app
        ((fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).obj M) ≫
      (fieldInvariantSkyscraperInverseSheaf.{u, w} k Ω).map
        ((fieldEquivariantStalkCounit.{u, w} k Ω).app M) = 𝟙 _) ∧
  (∀ Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w},
    (fieldEquivariantStalkUnit.{u, w} k Ω).app Q ≫
      (fieldInvariantSkyscraperSheafCone.{u, w} k Ω
        ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q)).π.app
          (SingleObj.star Gal(Ω/k)) =
    fieldStalkSkyscraperHomEquiv.{u, w} k Ω Q
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj Q) (𝟙 _)) ∧
  (∀ M : DiscreteAbelianAction.{u, max u w} Gal(Ω/k),
    (DiscreteAbelianAction.forget Gal(Ω/k)).map
        ((fieldEquivariantStalkCounit.{u, w} k Ω).app M) =
      (smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).map
        ((fieldInvariantSkyscraperSheafCone.{u, w} k Ω M).π.app (SingleObj.star Gal(Ω/k))) ≫
      (smallEtaleGeometricPointCommon.{u, w}
        (Spec.algebraMap k Ω)).skyscraperSheafAdjunction.counit.app
          ((fieldModuleAbAction.{u, w} k Ω M).V)) ∧
  ∀ (F : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{w})
      (U : (Spec (.of k)).Etale) (z : (fieldGeometricPoint k Ω).fiber.obj U)
      (c : F.obj.obj (op U)),
    (show FieldEquivariantFunctions.{u, w} k Ω U
      ((fieldGeometricStalkGaloisFunctor.{u, w} k Ω).obj
        ((liftCoefficients.{u, w} (Spec (.of k))).obj F)) from
      ((fieldEquivariantStalkUnit.{u, w} k Ω).app
        ((liftCoefficients.{u, w} (Spec (.of k))).obj F)).hom.app (op U) (ULift.up c)) z =
    (smallEtaleGeometricPointCommon.{u, w} (Spec.algebraMap k Ω)).toPresheafFiber U
      (ULift.up z) ((liftCoefficients.{u, w} (Spec (.of k))).obj F).obj (ULift.up c)

/-- The full actual equivariant stalk adjunction, additive Hom family
and both original triangles. -/
theorem original_field_equivariant_stalk_adjunction :
    FieldEquivariantStalkHomLaws.{u, w} k Ω ∧
      FieldEquivariantStalkUnitCounitLaws.{u, w} k Ω := by
  constructor
  · refine ⟨fieldEquivariantStalkHomAddEquiv_toEquiv.{u, w} k Ω,
      fun Q M f => (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).symm_apply_apply f,
      fun Q M h => (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).apply_symm_apply h,
      fun Q M f g => (fieldEquivariantStalkHomAddEquiv.{u, w} k Ω Q M).map_add f g,
      fieldEquivariantStalkHomAddEquiv_naturality_left.{u, w} k Ω,
      fieldEquivariantStalkHomAddEquiv_naturality_right.{u, w} k Ω,
      fieldEquivariantStalkHomAddEquiv_symm_naturality_left.{u, w} k Ω,
      fieldEquivariantStalkHomAddEquiv_symm_naturality_right.{u, w} k Ω,
      fieldStalkSkyscraperHomEquiv_invariant_iff.{u, w} k Ω,
      fieldEquivariantStalkToInverse_fac.{u, w} k Ω,
      fieldEquivariantStalkToInverse_germ_apply.{u, w} k Ω⟩
  · exact ⟨rfl, rfl, fieldEquivariantStalkUnit_germ.{u, w} k Ω,
      fieldEquivariantStalkCounit_germ.{u, w} k Ω,
      fieldEquivariantStalkUnit_naturality.{u, w} k Ω,
      fieldEquivariantStalkCounit_naturality.{u, w} k Ω,
      fieldEquivariantStalk_left_triangle.{u, w} k Ω,
      fieldEquivariantStalk_right_triangle.{u, w} k Ω,
      fieldEquivariantStalkUnit_inclusion.{u, w} k Ω,
      fieldEquivariantStalkCounit_underlying.{u, w} k Ω,
      fieldEquivariantStalkUnit_original_germ.{u, w} k Ω⟩

end AlgebraicGeometry.Scheme.DerivedSections
