/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/EtaleCohomology/GlobalSectionsClosed/InverseImage.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Upstream project authors: Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBaseChangeContinuity

/-!
# Original base-change objects and their terminal objects
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u v

namespace AlgebraicGeometry.Scheme.DerivedSections

open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels (etaleBaseChange)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Scheme.DerivedSections.smallEtaleBaseChange_isContinuous
attribute [local instance] AlgebraicGeometry.Scheme.DerivedSections.smallEtaleBaseChange_preservesFiniteLimits

/-- The base change of an étale `Y`-scheme `V` along `f : X ⟶ Y` is `X ×_Y V`: its underlying
scheme is by definition the fibre product `V ×_Y X`, and this is the canonical isomorphism with
`X ×_Y V`. -/
public def smallEtaleBaseChangeObjIso {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    ((etaleBaseChange f).obj V).left ≅ pullback f V.hom :=
  pullbackSymmetry V.hom f

/-- The object formula `V/Y ↦ X ×_Y V/X` for the base-change functor `u : Y_étale → X_étale`:
under `smallEtaleBaseChangeObjIso`, the structure morphism of the base change of `V` to `X` is
the first projection `X ×_Y V ⟶ X`. -/

public theorem smallEtaleBaseChangeObjIso_hom_fst {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    (smallEtaleBaseChangeObjIso f V).hom ≫ pullback.fst f V.hom =
      ((etaleBaseChange f).obj V).hom :=
  pullbackSymmetry_hom_comp_fst V.hom f

/-- An étale scheme over `X` whose structure morphism is an isomorphism is a final object of the
small étale site of `X`: a morphism into it over `X` is forced to be the structure morphism of
the source composed with the inverse. -/
public def isTerminalOfIsIsoHom {X : Scheme.{u}} (A : X.Etale) [IsIso A.hom] :
    IsTerminal A := by
  refine IsTerminal.ofUniqueHom
    (fun B ↦ MorphismProperty.Over.homMk (B.hom ≫ inv A.hom) (by simp) trivial) ?_
  intro B m
  apply MorphismProperty.Over.Hom.ext
  have hw : m.left ≫ A.hom = B.hom := MorphismProperty.Over.w m
  -- Do NOT name `MorphismProperty.Over.homMk` in a simp set: that mints the equation lemma
  -- `CategoryTheory.MorphismProperty.Over.homMk.eq_1` in MATHLIB's namespace, declared by THIS
  -- module, and two modules each minting it are mutually unimportable under the module system.
  change m.left = B.hom ≫ inv A.hom
  rw [← hw, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Base change along `i : Z ⟶ X` carries a final object of the small étale site of `X` to a
final object of the small étale site of `Z`: the final object is `X` itself over `X`, and its
base change is `X ×_X Z`, whose structure morphism to `Z` is an isomorphism. -/
public def isTerminalSmallEtaleBaseChangeObj {X Z : Scheme.{u}} (i : Z ⟶ X) {A : X.Etale}
    (hA : IsTerminal A) : IsTerminal ((etaleBaseChange i).obj A) := by
  have hX : IsIso (Scheme.Etale.mk (𝟙 X)).hom := inferInstanceAs (IsIso (𝟙 X))
  have hZ : IsIso ((etaleBaseChange i).obj (Scheme.Etale.mk (𝟙 X))).hom :=
    pullback_snd_iso_of_left_iso (𝟙 X) i
  exact IsTerminal.ofIso
    (isTerminalOfIsIsoHom ((etaleBaseChange i).obj (Scheme.Etale.mk (𝟙 X))))
    ((etaleBaseChange i).mapIso
      (hA.uniqueUpToIso (isTerminalOfIsIsoHom (Scheme.Etale.mk (𝟙 X))))).symm

end AlgebraicGeometry.Scheme.DerivedSections
