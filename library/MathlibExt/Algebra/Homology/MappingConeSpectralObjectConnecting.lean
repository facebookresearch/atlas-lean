/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-! The connecting morphism of a precomposed cone spectral object in homology coordinates. -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type w} [Category J] (F : J ⥤ CochainComplex C ℤ)

/-- Precomposition sends the connecting morphism to the corresponding composition cone. -/
lemma spectralObjectMappingCone_precomp_delta {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    ((HomotopyCategory.spectralObjectMappingCone C).precomp F).δ f g =
      ShiftedHom.map (mappingConeCompTriangle (F.map f) (F.map g)).mor₃
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)) := by
  dsimp [CategoryTheory.Triangulated.SpectralObject.precomp,
    CategoryTheory.Triangulated.SpectralObject.δ,
    HomotopyCategory.spectralObjectMappingCone,
    HomotopyCategory.composableArrowsFunctor,
    Functor.mapComposableArrowsObjMk₁Iso]
  simp only [mappingCone.map_id]
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let X := mappingCone (F.map g)
  let Y := mappingCone (F.map f)
  let t : ShiftedHom X Y (1 : ℤ) := (mappingConeCompTriangle (F.map f) (F.map g)).mor₃
  let d : ShiftedHom (Q.obj X) (Q.obj Y) (1 : ℤ) := ShiftedHom.map t Q
  let U := CategoryTheory.shiftFunctor (HomotopyCategory C (ComplexShape.up ℤ)) (1 : ℤ)
  let r := U.map (Q.map (𝟙 Y))
  have hr : r = 𝟙 (U.obj (Q.obj Y)) :=
    (congrArg (fun a : Q.obj Y ⟶ Q.obj Y => U.map a) (Q.map_id Y)).trans
      (U.map_id (Q.obj Y))
  change Q.map (𝟙 X) ≫ (d ≫ r) = d
  calc
    _ = 𝟙 (Q.obj X) ≫ (d ≫ r) :=
      congrArg (fun a : Q.obj X ⟶ Q.obj X => a ≫ (d ≫ r)) (Q.map_id X)
    _ = d ≫ r := Category.id_comp (d ≫ r)
    _ = d ≫ 𝟙 (U.obj (Q.obj Y)) := congrArg (fun a => d ≫ a) hr
    _ = d := Category.comp_id d

/-- Homology coordinates identify the spectral connecting map with the cone boundary. -/
lemma spectralObjectMappingCone_precomp_homology_delta
    {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    (n n' : ℤ) (h : n + 1 = n') :
    (((HomotopyCategory.spectralObjectMappingCone C).precomp F).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)).δ f g n n' h =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app
          (mappingCone (F.map g)) ≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
          (mappingConeCompTriangle (F.map f) (F.map g)).mor₃ n n' (by omega) ≫
        (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').inv.app
          (mappingCone (F.map f)) := by
  let S := (HomotopyCategory.spectralObjectMappingCone C).precomp F
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let homotopyHomology := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let cochainHomology := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  have hShift : (1 : ℤ) + n = n' := (add_comm 1 n).trans h
  let X := mappingCone (F.map g)
  let Y := mappingCone (F.map f)
  let t : ShiftedHom X Y (1 : ℤ) := (mappingConeCompTriangle (F.map f) (F.map g)).mor₃
  let d : ShiftedHom (Q.obj X) (Q.obj Y) (1 : ℤ) := ShiftedHom.map t Q
  let dOriginal : ShiftedHom (Q.obj X) (Q.obj Y) (1 : ℤ) := S.δ f g
  have hd : dOriginal = d := spectralObjectMappingCone_precomp_delta F f g
  have hMap : (S.mapHomologicalFunctor homotopyHomology).δ f g n n' h =
      homotopyHomology.shiftMap dOriginal n n' hShift :=
    S.mapHomologicalFunctor_δ homotopyHomology f g n n' h
  let a := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app X
  let b := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').inv.app Y
  let e : X.homology n ⟶ Y.homology n' := cochainHomology.shiftMap t n n' hShift
  have hFactors : homotopyHomology.shiftMap d n n' hShift = a ≫ e ≫ b :=
    HomotopyCategory.homologyFunctor_shiftMap t n n' hShift
  change (S.mapHomologicalFunctor homotopyHomology).δ f g n n' h = a ≫ e ≫ b
  exact hMap.trans
    ((congrArg (fun z : ShiftedHom (Q.obj X) (Q.obj Y) (1 : ℤ) =>
        homotopyHomology.shiftMap z n n' hShift) hd).trans hFactors)

end CochainComplex
