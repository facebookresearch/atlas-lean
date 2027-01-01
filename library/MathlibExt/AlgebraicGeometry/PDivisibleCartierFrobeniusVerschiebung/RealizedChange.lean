/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.SpecChange

/-!
# Pullback and realization of finite Hopf algebras

Along any map `Spec S ⟶ Spec R`, pullback preserves finite locally free commutative group
schemes. For a homomorphism of commutative rings `R → S`, realization of scalar extension
on finite projective bicommutative Hopf algebras agrees naturally with this pullback.
-/

@[expose] public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open scoped TensorProduct CategoryTheory.Obj
open FiniteLocallyFreeBicommutativeHopfAlgCat
open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

variable (R S : Type) [CommRing R] [CommRing S]

/-- The contravariant realization of finite Hopf algebras by their group schemes. -/
abbrev geom (R : Type) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

/-- Forget the affine and finite locally free property proofs, retaining the group object. -/
abbrev rawGrp (R : Type) [CommRing R] :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty (.of R)).ι ⋙ (affineGroupSchemeProperty (.of R)).ι

/-- Pull back a finite locally free commutative affine group scheme in the scheme slice. -/
def pullGroups (f : Spec (.of S) ⟶ Spec (.of R)) : Groups R ⥤ Groups S where
  obj X := by
    let P := Over.pullback f
    let Y := P.mapGrp.obj X.obj.obj
    have hf : IsFinite Y.X.hom := inferInstanceAs (IsFinite (pullback.snd X.obj.obj.X.hom f))
    refine ⟨⟨Y, (affineGroupSchemeProperty_iff Y).mpr ?_⟩, ?_⟩
    · exact isAffine_of_isAffineHom Y.X.hom
    · rw [finiteLocallyFreeCommAffineGroupSchemeProperty_iff]
      exact ⟨hf, inferInstanceAs (Flat (pullback.snd X.obj.obj.X.hom f)),
        inferInstanceAs (LocallyOfFinitePresentation (pullback.snd X.obj.obj.X.hom f)),
        inferInstanceAs (IsCommMonObj (P.obj X.obj.obj.X))⟩
  map g := ObjectProperty.homMk (ObjectProperty.homMk ((Over.pullback f).mapGrp.map g.hom.hom))
  map_id X := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (Over.pullback f).mapGrp.map_id X.obj.obj
  map_comp g h := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (Over.pullback f).mapGrp.map_comp g.hom.hom h.hom.hom

variable [Algebra R S]

/-- Realize finite Hopf algebras directly as group objects in the scheme slice. -/
abbrev rawHopfSpec (R : Type) [CommRing R] :=
  (forget₂ (Hopf R) (_root_.CommHopfAlgCat R)).op ⋙ hopfSpec (.of R)

/-- Pullback of Hopf spectra as a natural isomorphism of group-valued functors. -/
def rawSpecChange : (extendHopf R S).op ⋙ rawHopfSpec S ≅
    rawHopfSpec R ⋙ (Over.pullback (baseSpecMap R S)).mapGrp :=
  NatIso.ofComponents (fun A => (pullSpecIso R S A.unop).symm)
    (fun f => pullSpecIso_inv_natural R S f.unop)

/-- Scalar extension on finite Hopf algebras realizes pullback of the associated group schemes. -/
def realizedChange : (extendHopf R S).op ⋙ (geom S).functor ≅
    (geom R).functor ⋙ pullGroups R S (baseSpecMap R S) := by
  let W := (Functor.whiskeringRight (Hopf R)ᵒᵖ _ _).obj (rawGrp S)
  apply W.preimageIso
  exact Functor.isoWhiskerLeft (extendHopf R S).op (functorCompιIso S) ≪≫ rawSpecChange R S ≪≫
    Functor.isoWhiskerRight (functorCompιIso R).symm (Over.pullback (baseSpecMap R S)).mapGrp

/-- The pullback comparison after forgetting the finite-locally-free property proofs. -/
theorem realizedChange_underlying (A : Hopf R) :
    (rawGrp S).map ((realizedChange R S).hom.app (op A)) =
      (functorCompιIso S).hom.app (op ((extendHopf R S).obj A)) ≫ (pullSpecIso R S A).inv ≫
        (Over.pullback (baseSpecMap R S)).mapGrp.map ((functorCompιIso R).inv.app (op A)) := by
  let W := (Functor.whiskeringRight (Hopf R)ᵒᵖ _ _).obj (rawGrp S)
  let u := Functor.isoWhiskerLeft (extendHopf R S).op (functorCompιIso S) ≪≫ rawSpecChange R S ≪≫
    Functor.isoWhiskerRight (functorCompιIso R).symm (Over.pullback (baseSpecMap R S)).mapGrp
  exact congrArg (fun z => NatTrans.app z (op A)) (W.map_preimage
    (X := (extendHopf R S).op ⋙ (geom S).functor)
      (Y := (geom R).functor ⋙ pullGroups R S (baseSpecMap R S)) u.hom)

end MathlibExt.CartierFV
