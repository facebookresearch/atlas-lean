/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupTorsorGeometry.Points

/-!
# Restricting a torsor

Pulling a torsor back along a monomorphism of bases restricts its action to the inverse
image. For two generalized points in the same fiber of the restriction, the unique group
element carrying one to the other is the one relating their images in the original torsor.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.GroupTorsorGeometry

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open _root_.AlgebraicGeometry

universe u
variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {T V : Over S}

/-- Restrict a torsor along a monomorphism of bases using the scheme pullback. -/
def Torsor.reindexOfMono (P : Torsor G T) (f : V ⟶ T) [Mono f] : Reindex G P f := by
  let X := pullback P.projection f
  let i : X ⟶ P.total := pullback.fst _ _
  let p : X ⟶ V := pullback.snd _ _
  have sq : IsPullback i p P.projection f := .of_hasPullback _ _
  have hi : Mono i := sq.mono_fst_of_mono
  let a : G ⊗ X ⟶ X := sq.lift ((G ◁ i) ≫ γ[G,P.total]) (snd G X ≫ p) (by
    simp only [Category.assoc, P.invariant, whiskerLeft_snd_assoc, ← sq.w])
  have ha : a ≫ i = (G ◁ i) ≫ γ[G,P.total] := sq.lift_fst ..
  letI restricted : ModObj G X := {
    smul := a
    one_smul := by
      change η[G] ▷ X ≫ a = (λ_ X).hom
      apply (cancel_mono i).1
      simp only [Category.assoc, ha, ← whisker_exchange_assoc, ModObj.one_smul_self,
        leftUnitor_naturality]
    mul_smul := by
      change μ[G] ▷ X ≫ a = (α_ G G X).hom ≫ G ◁ a ≫ a
      apply (cancel_mono i).1
      simp only [Category.assoc, ha, ← whisker_exchange_assoc, ModObj.mul_smul_self,
        associator_naturality_right_assoc, ← whiskerLeft_comp_assoc] }
  have equiv : IsModHom G i := ⟨ha⟩
  have hinv : γ[G,X] ≫ p = snd G X ≫ p := sq.lift_snd ..
  have sq' := sq.map (Over.forget S)
  let R : Torsor G V := {
    total := X
    projection := p
    action := restricted
    invariant := hinv
    flat := MorphismProperty.of_isPullback sq' P.flat
    presentation := MorphismProperty.of_isPullback sq' P.presentation
    surjective := MorphismProperty.of_isPullback sq' P.surjective
    relation_isIso := (isIso_relation_iff hinv).mpr (by
      intro Z x y w
      have w' : (x ≫ i) ≫ P.projection = (y ≫ i) ≫ P.projection := by
        simpa only [Category.assoc, sq.w] using congrArg (· ≫ f) w
      obtain ⟨k, hk, unique⟩ := P.existsUnique_smul_eq (x ≫ i) (y ≫ i) w'
      refine ⟨k, (cancel_mono i).1 (by simpa using hk), ?_⟩
      intro l hl
      exact unique l (by simpa using congrArg (· ≫ i) hl)) }
  exact {
    torsor := R
    comparison := Iso.refl _
    projection := Category.id_comp p
    action := by
      change a ≫ (𝟙 X ≫ i) = G ◁ (𝟙 X ≫ i) ≫ γ[G,P.total]
      simpa only [Category.id_comp] using ha }

end MathlibExt.AlgebraicGeometry.GroupTorsorGeometry
