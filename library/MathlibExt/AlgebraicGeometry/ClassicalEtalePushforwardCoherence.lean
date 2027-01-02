/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence

/-!
# Unit and composition comparisons for étale direct images

The direct image of a module `M` along `f : X ⟶ Y` has sections `M(U ×[Y] X)` on an étale test
scheme `U` over `Y`. For `f = 𝟙 X` the first projection identifies `U ×[X] X` with `U`, and for a
composite the pasting isomorphism identifies the base change with the iterated one. Restriction
along the inverses of these isomorphisms gives the unit and composition comparisons of direct
images. It is linear because the ring map of each direct image pulls functions back along the first
projection, and the first projections correspond under these isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence

universe u

public noncomputable section

section RingMaps

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {X Y Z : Scheme.{u}}

-- Base change along an identity is the identity functor, through the first projections.
private def baseChangeUnit (X : Scheme.{u}) : EtaleBaseChangeUnitSource X where
  iso := NatIso.ofComponents
    (fun U ↦ MorphismProperty.Over.isoMk (asIso (pullback.fst U.hom (𝟙 X)) :)
      (pullback.condition.trans (Category.comp_id _)))
    (fun _ ↦ MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _))
  normalized _ := rfl

-- The ring map of `f` followed by restriction along `a` is pullback of functions along the
-- composite of `a` with the first projection.
private theorem ringMap_comp_map {f : X ⟶ Y} (D : EtaleRingedMapSource O f) (U : Y.Etale)
    {V : X.Etale} (a : V ⟶ (etaleBaseChange f).obj U) :
    D.ringMap.hom.app (op U) ≫ (etaleStructurePresheaf X).map a.op =
      (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (a.left ≫ pullback.fst U.hom f).op :=
  (congrArg (· ≫ _) (D.ringMap_eq U)).trans
    ((Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map_comp (pullback.fst U.hom f).op a.left.op).symm

-- Restriction along the inverse of the first projection undoes the ring map of `𝟙 X`.
private theorem ringMap_unit (D : EtaleRingedMapSource O (𝟙 X)) (U : X.Etale) :
    D.ringMap.hom.app (op U) ≫
      (etaleStructurePresheaf X).map ((baseChangeUnit X).iso.inv.app U).op = 𝟙 _ := by
  have h : ((baseChangeUnit X).iso.inv.app U).left ≫ pullback.fst U.hom (𝟙 X) = 𝟙 U.left :=
    congrArg (·.left) ((baseChangeUnit X).iso.inv_hom_id_app U)
  rw [ringMap_comp_map, h]
  exact (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map_id (op U.left)

-- Restriction along pullback pasting turns the ring map of `f ≫ g` into that of `g` followed by
-- that of `f`.
private theorem ringMap_comp {f : X ⟶ Y} {g : Y ⟶ Z} (D : EtaleRingedMapSource O f)
    (E : EtaleRingedMapSource O g) (F : EtaleRingedMapSource O (f ≫ g)) (U : Z.Etale) :
    F.ringMap.hom.app (op U) ≫
        (etaleStructurePresheaf X).map ((etaleBaseChangeComp f g).inv.app U).op =
      E.ringMap.hom.app (op U) ≫ D.ringMap.hom.app (op ((etaleBaseChange g).obj U)) := by
  have h : ((etaleBaseChangeComp f g).inv.app U).left ≫ pullback.fst U.hom (f ≫ g) =
      pullback.fst (pullback.snd U.hom g) f ≫ pullback.fst U.hom g := by
    change ((pullbackLeftPullbackSndIso U.hom g f).hom ≫ (pullback.congrHom rfl rfl).inv) ≫ _ = _
    simp
  rw [ringMap_comp_map, h, D.ringMap_eq, E.ringMap_eq]
  exact (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map_comp (pullback.fst U.hom g).op
    (pullback.fst (pullback.snd U.hom g) f).op

end RingMaps

/-- Adapt the native pullback-pasting comparisons, fixing their action on every test section. -/
def classical_etale_pushforward_coherence
    (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O) :
    EtalePushforwardCoherence L where
  baseId := baseChangeUnit
  idIso X :=
    letI := (L.ringed (𝟙 X)).continuous
    SheafOfModules.pushforwardCongr₂ (F := 𝟭 X.Etale) (L.ringed (𝟙 X)).ringMap
        (ψ := 𝟙 (etaleStructureRing O X)) (baseChangeUnit X).iso.symm
        (ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun U ↦ ringMap_unit _ U.unop) ≪≫
      SheafOfModules.pushforwardId _
  id_eq _ _ _ := rfl
  compIso {X Y Z} f g :=
    letI := (L.ringed f).continuous
    letI := (L.ringed g).continuous
    letI := (L.ringed (f ≫ g)).continuous
    letI := Functor.isContinuous_comp (etaleBaseChange g) (etaleBaseChange f)
      Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology
    SheafOfModules.pushforwardCongr₂ (L.ringed (f ≫ g)).ringMap (etaleBaseChangeComp f g).symm
        (by exact ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun U ↦
          ringMap_comp (L.ringed f) (L.ringed g) (L.ringed (f ≫ g)) U.unop) ≪≫
      (SheafOfModules.pushforwardComp (L.ringed g).ringMap (L.ringed f).ringMap).symm
  comp_eq _ _ _ _ := rfl
