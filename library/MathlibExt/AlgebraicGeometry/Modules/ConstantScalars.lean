/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.StalkExactness
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Sheaves.Sheafify

/-!
# Constant scalars on a scheme over a field

A scheme over a field has a map from the constant ring sheaf to its
structure sheaf. At every point the stalk of this constant sheaf is a
field. Thus extension from it is exact and gives projective stalk modules.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) (y : Y)

/-- The stalk of a constant sheaf of commutative rings is the coefficient
ring, by `TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso` and
`isColimitConstCocone`. -/
def constantStalkIso {X : TopCat.{u}} (A : CommRingCat.{u}) (x : X) :
    TopCat.Presheaf.stalk
      ((constantSheaf (Opens.grothendieckTopology X) CommRingCat.{u}).obj A).obj x ≅ A :=
  letI := IsFiltered.isConnected (OpenNhds x)ᵒᵖ
  let F : X.Presheaf CommRingCat.{u} := (CategoryTheory.Functor.const _).obj A
  letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ F
  (asIso ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map
    (toSheafify (Opens.grothendieckTopology X) F))).symm ≪≫
      (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ F)).coconePointUniqueUpToIso
        (isColimitConstCocone (OpenNhds x)ᵒᵖ A)

/-- The ring sheaf map induced by the structural homomorphism on
global sections, via `constantSheafAdj`. -/
def constantToStructure :
    (constantSheaf (Opens.grothendieckTopology Y) CommRingCat.{u}).obj (.of k) ⟶ Y.sheaf :=
  (constantSheafAdj _ _ isTerminalTop).homEquiv _ _ |>.symm
    ((ΓSpecIso (.of k)).inv ≫ p.appTop)

/-- Each coefficient stalk is a field, using `MulEquiv.isField` and
`constantStalkIso`. -/
theorem constantStalk_isField (k : Type u) [Field k] :
    IsField ↑(TopCat.Presheaf.stalk
      ((constantSheaf (Opens.grothendieckTopology Y) CommRingCat.{u}).obj (.of k)).obj y) :=
  MulEquiv.isField (Field.toIsField k)
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv (constantStalkIso (.of k) y)).toMulEquiv

/-- Extension of scalars from a commutative ring known to be a field
preserves finite limits, by `ModuleCat.preservesFiniteLimits_extendScalars_of_flat`. -/
lemma preservesFiniteLimits_of_isField {A B : Type u} [CommRing A] [CommRing B]
    (h : IsField A) (g : A →+* B) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} g) := by
  apply ModuleCat.preservesFiniteLimits_extendScalars_of_flat
  let := h.toField
  let := g.toAlgebra
  exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A B)

/-- The map on stalk rings induced by the map from the constant sheaf. -/
def scalarMap :
    ↑(TopCat.Presheaf.stalk
      ((constantSheaf (Opens.grothendieckTopology Y) CommRingCat.{u}).obj (.of k)).obj y) →+*
      ↑(Y.presheaf.stalk y) :=
  ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} y).map (constantToStructure p).hom).hom

set_option backward.isDefEq.respectTransparency.types false in
/-- The map of underlying ring sheaves over the identity map of spaces
given by the scalar action. -/
def structureAction :
    (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj
      ((constantSheaf (Opens.grothendieckTopology Y) CommRingCat.{u}).obj (.of k)) ⟶
    ((Opens.map (𝟙 (Y : TopCat))).sheafPushforwardContinuous _ _ _).obj Y.ringCatSheaf where
  hom := CategoryTheory.Functor.whiskerRight (constantToStructure p).hom _

/-- Modules over the constant sheaf of the ground field. -/
abbrev coefficientModules (k : Type u) [Field k] (Y : Scheme.{u}) :=
  SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj
    ((constantSheaf (Opens.grothendieckTopology Y) CommRingCat.{u}).obj (.of k)))

/-- Restrict the action to the constant sheaf of the ground field. -/
def forgetStructure : Y.Modules ⥤ coefficientModules k Y :=
  SheafOfModules.pushforward (structureAction p)

set_option backward.isDefEq.respectTransparency.types false in
/-- Freely extend the ground field action to the structure sheaf. -/
def extendStructure : coefficientModules k Y ⥤ Y.Modules :=
  SheafOfModules.pullback (structureAction p)

set_option backward.isDefEq.respectTransparency.types false in
/-- The scalar adjunction is the pullback and pushforward adjunction
over the identity of the underlying space. -/
def structureAdjunction : extendStructure p ⊣ forgetStructure p :=
  SheafOfModules.pullbackPushforwardAdjunction (structureAction p)

/-- On a scheme `Y` over a field `k`, extension of scalars from the constant sheaf of `k` to
the structure sheaf is left adjoint to restriction of scalars. -/
instance extendStructure_isLeftAdjoint : (extendStructure p).IsLeftAdjoint :=
  (structureAdjunction p).isLeftAdjoint

/-- On a scheme `Y` over a field `k`, restriction of scalars from the structure sheaf to
the constant sheaf of `k` is right adjoint to extension of scalars. -/
instance forgetStructure_isRightAdjoint : (forgetStructure p).IsRightAdjoint :=
  (structureAdjunction p).isRightAdjoint

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts in
/-- On a scheme over a field `k`, extending scalars from the constant sheaf of `k` to the
structure sheaf preserves addition of module morphisms. -/
instance extendStructure_additive : (extendStructure p).Additive :=
  (extendStructure p).additive_of_preservesBinaryBiproducts

/-- On a scheme over a field `k`, restricting scalars from the structure sheaf to the
constant sheaf of `k` preserves addition of module morphisms. -/
instance forgetStructure_additive : (forgetStructure p).Additive :=
  (forgetStructure p).additive_of_preserves_binary_products

/-- The endofunctor freely extending the underlying sheaf of vector spaces. -/
abbrev freeLayer : Y.Modules ⥤ Y.Modules := forgetStructure p ⋙ extendStructure p

/-- Compatibility of the scalar action on stalks with the scalar action on
sections, by `TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
lemma scalarMap_germ (U : Y.Opens) (h : y ∈ U)
    (a : ((constantSheaf (Opens.grothendieckTopology Y) CommRingCat.{u}).obj
      (.of k)).obj.obj (op U)) :
    scalarMap p y (TopCat.Presheaf.germ
      ((constantSheaf (Opens.grothendieckTopology Y) CommRingCat.{u}).obj
        (.of k)).obj U y h a) = Y.presheaf.germ U y h ((structureAction p).hom.app (op U) a) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U y h (constantToStructure p).hom a

/-- A free layer acts on stalks by restricting and extending scalars along
the map from the coefficient stalk, by `pushStalk` and `pullStalk`. -/
def freeLayerStalk : freeLayer p ⋙ stalk y ≅
    stalk y ⋙ ModuleCat.restrictScalars (scalarMap p y) ⋙
      ModuleCat.extendScalars (scalarMap p y) :=
  let T := (constantSheaf (Opens.grothendieckTopology Y) CommRingCat.{u}).obj (.of k)
  let a := pullStalk (𝟙 (Y : TopCat)) Y.sheaf T (structureAction p) y
    (scalarMap p y) (scalarMap_germ p y)
  let b := pushStalk (𝟙 (Y : TopCat)) Y.sheaf T (structureAction p) y
    (scalarMap p y) (scalarMap_germ p y) Topology.IsInducing.id
  CategoryTheory.Functor.isoWhiskerLeft (forgetStructure p) a ≪≫
    CategoryTheory.Functor.isoWhiskerRight b (ModuleCat.extendScalars (scalarMap p y))

/-- On a scheme over a field, restricting scalars to the constant field sheaf and extending
them back to the structure sheaf preserves coproducts indexed by `ℕ`. -/
instance freeLayer_preservesCountable :
    PreservesColimitsOfShape (Discrete ℕ) (freeLayer p) := by
  apply preservesCoproducts_of_stalk
  intro y
  exact preservesColimitsOfShape_of_natIso (freeLayerStalk p y).symm

/-- On a scheme over a field, restricting scalars to the constant field sheaf and extending
them back to the structure sheaf preserves homology of short complexes of module sheaves. -/
instance freeLayer_preservesHomology : (freeLayer p).PreservesHomology := by
  apply ((freeLayer p).exact_tfae.out 2 3).mp
  intro S hS
  apply exact_of_stalk
  intro y
  let ρ := scalarMap p y
  have := preservesFiniteLimits_of_isField (constantStalk_isField y k) ρ
  exact ShortComplex.exact_of_iso (S.mapNatIso (freeLayerStalk p y).symm)
    (((hS.map (stalk y)).map (ModuleCat.restrictScalars ρ)).map (ModuleCat.extendScalars ρ))

/-- Each stalk of a free layer is projective. The coefficient stalk is
a field, so its modules are projective by `ModuleCat.projective_of_free`,
and scalar extension preserves projectivity by `Adjunction.map_projective`. -/
theorem projective_freeLayer_stalk (M : Y.Modules) :
    Projective ((stalk y).obj ((freeLayer p).obj M)) := by
  refine Projective.of_iso ((freeLayerStalk p y).app M).symm ?_
  let V := (ModuleCat.restrictScalars (scalarMap p y)).obj ((stalk y).obj M)
  let := (constantStalk_isField y k).toField
  apply (ModuleCat.extendRestrictScalarsAdj (scalarMap p y)).map_projective V
  exact ModuleCat.projective_of_free (Module.Free.chooseBasis _ V)

variable {X : Scheme.{u}} (i : X ⟶ Y) (x : X)

/-- After pullback to any scheme over `Y`, the stalk of a free layer is
extension from the field stalk directly to the new local ring, by
`ModuleCat.extendScalarsComp`. -/
def freeLayerPullbackStalk :
    freeLayer p ⋙ pullback i ⋙ stalk x ≅
      stalk (i x) ⋙ ModuleCat.restrictScalars (scalarMap p (i x)) ⋙
        ModuleCat.extendScalars ((i.stalkMap x).hom.comp (scalarMap p (i x))) :=
  CategoryTheory.Functor.isoWhiskerLeft _ (pullbackStalk x i) ≪≫
    CategoryTheory.Functor.isoWhiskerRight (freeLayerStalk p (i x))
      (ModuleCat.extendScalars (i.stalkMap x).hom) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft
      (stalk (i x) ⋙ ModuleCat.restrictScalars (scalarMap p (i x)))
      (ModuleCat.extendScalarsComp _ _).symm

/-- For `Y` over a field, any scheme morphism `i : X ⟶ Y`, and any point `x` of `X`, applying
`freeLayer p` on `Y`, pulling back along `i`, and taking the stalk at `x` preserves homology
of short complexes of module sheaves. -/
instance freeLayerPullbackStalk_preservesHomology :
    (freeLayer p ⋙ pullback i ⋙ stalk x).PreservesHomology := by
  apply ((freeLayer p ⋙ pullback i ⋙ stalk x).exact_tfae.out 2 3).mp
  intro S hS
  let ρ := scalarMap p (i x)
  let g := (i.stalkMap x).hom.comp ρ
  have := preservesFiniteLimits_of_isField (constantStalk_isField (i x) k) g
  exact ShortComplex.exact_of_iso (S.mapNatIso (freeLayerPullbackStalk p i x).symm)
    (((hS.map (stalk (i x))).map (ModuleCat.restrictScalars ρ)).map (ModuleCat.extendScalars g))

end AlgebraicGeometry.Scheme.Modules
