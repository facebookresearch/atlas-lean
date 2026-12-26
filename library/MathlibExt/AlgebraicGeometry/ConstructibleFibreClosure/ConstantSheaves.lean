/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralEtaleCoherentFamilies

/-!
# Finite local constancy under inverse image

Compare the two constant-sheaf adjunctions at the identity object
and its base change. Pull back a trivializing étale cover, retaining
the original finite left modules.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GeneralEtalePullbackCoherence
open GeneralEtaleCoefficientModels hiding pullback

namespace MathlibExt.AlgebraicGeometry.ConstructibleFibreClosure

variable (Λ : Type) [Ring Λ]
  [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), EtalePullbackSource Λ f)
  {X Y : Scheme.{0}}

local notation "pb" => GeneralEtaleCoefficientModels.pullback

private noncomputable def terminalOfIso (T : X.Etale) [IsIso T.hom] : IsTerminal T :=
  IsTerminal.ofUniqueHom (fun A ↦ MorphismProperty.Over.homMk (A.hom ≫ inv T.hom))
    (fun A m ↦ by
      apply MorphismProperty.Over.Hom.ext
      exact (IsIso.eq_comp_inv _).mpr (MorphismProperty.Over.w m))

private noncomputable def constantIso (f : X ⟶ Y) (M : ModuleCat.{1} Λ) :
    (pb Λ (S f)).obj (constantModule Λ Y M) ≅ constantModule Λ X M := by
  let T : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) (by infer_instance)
  have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 Y))
  let T' := (ClassicalComplexesSourceModels.etaleBaseChange f).obj T
  have : IsIso T'.hom := inferInstanceAs (IsIso (pullback.snd T.hom f))
  let a := (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{1} Λ)
    (terminalOfIso T)).comp (adjunction Λ S f)
  let b := constantSheafAdj X.smallEtaleTopology (ModuleCat.{1} Λ) (terminalOfIso T')
  exact (a.leftAdjointUniq b).app M

/-- For a commutative square of schemes the two iterated inverse images of
a sheaf of left modules are isomorphic by `pullbackComp` on the two sides. -/
public noncomputable def squareIso {V W : Scheme.{0}} (p : V ⟶ X) (f : X ⟶ Y)
    (q : V ⟶ W) (g : W ⟶ Y) (h : p ≫ f = q ≫ g) (F : CoefficientSheaves Λ Y) :
    (pb Λ (S p)).obj ((pb Λ (S f)).obj F) ≅ (pb Λ (S q)).obj ((pb Λ (S g)).obj F) :=
  (pullbackComp Λ S p f).app F ≪≫
    eqToIso (congrArg (fun a ↦ (pb Λ (S a)).obj F) h) ≪≫
    (pullbackComp Λ S q g).symm.app F

/-- A sheaf of left modules on the small étale site is finite locally constant
if it is isomorphic to the inverse image of a finite locally constant sheaf. -/
public lemma finite_inverse_image (f : X ⟶ Y) (F : CoefficientSheaves Λ Y)
    (h : IsFiniteLocallyConstant Λ S Y F) (G : CoefficientSheaves Λ X)
    (e : G ≅ (pb Λ (S f)).obj F) : IsFiniteLocallyConstant Λ S X G := by
  have : Scheme.etalePrecoverage.{0}.IsStableUnderBaseChange := by
    let P : MorphismProperty Scheme.{0} := @Etale
    have := Scheme.isJointlySurjectivePreserving P
    have : P.IsStableUnderBaseChange := inferInstanceAs
      (MorphismProperty.IsStableUnderBaseChange (@Etale : MorphismProperty Scheme.{0}))
    exact inferInstanceAs (Scheme.precoverage P).IsStableUnderBaseChange
  obtain ⟨U, hU⟩ := h
  refine ⟨U.pullback₁ f, fun i ↦ ?_⟩
  obtain ⟨M, hM, ⟨a⟩⟩ := hU i
  let p := pullback.fst f (U.f i)
  let q := pullback.snd f (U.f i)
  exact ⟨M, hM, ⟨(pb Λ (S p)).mapIso e ≪≫ squareIso Λ S p f q (U.f i)
    pullback.condition F ≪≫ (pb Λ (S q)).mapIso a ≪≫ constantIso Λ S q M⟩⟩

end MathlibExt.AlgebraicGeometry.ConstructibleFibreClosure
