/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.PointStalk
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Pullback of quasi-isomorphisms between complexes of modules with projective stalks

The inverse image of sheaves of modules along a morphism of ringed sites with enough points
preserves quasi-isomorphisms between bounded above complexes whose terms have projective stalks.
-/

open CategoryTheory Limits Opposite GrothendieckTopology

universe u v₁ u₁ v₂ u₂

public section

/-- A family of exact functors that jointly reflects isomorphisms jointly reflects
quasi-isomorphisms. -/
private theorem quasiIso_of_jointlyReflectIsomorphisms {A : Type*} [Category* A] [Abelian A]
    {I : Type*} {B : I → Type*} [∀ i, Category* (B i)] [∀ i, Abelian (B i)] {F : ∀ i, A ⥤ B i}
    [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]
    (hF : JointlyReflectIsomorphisms F) {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex A c} (f : K ⟶ L)
    (hf : ∀ i, QuasiIso (((F i).mapHomologicalComplex c).map f)) : QuasiIso f := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have (i : I) : IsIso ((F i).map (HomologicalComplex.homologyMap f j)) := by
    have h₁ : IsIso (HomologicalComplex.homologyMap (((F i).mapHomologicalComplex c).map f) j) := by
      rw [← quasiIsoAt_iff_isIso_homologyMap]
      infer_instance
    have h₂ := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A c j).map f) (F i)
    have h₃ : IsIso ((((HomologicalComplex.shortComplexFunctor A c j).obj K).mapHomologyIso
        (F i)).hom ≫ (F i).map (HomologicalComplex.homologyMap f j)) := by
      refine h₂ ▸ ?_
      exact IsIso.comp_isIso' h₁ inferInstance
    exact IsIso.of_isIso_comp_left (((HomologicalComplex.shortComplexFunctor A c j).obj
      K).mapHomologyIso (F i)).hom _
  exact hF.isIso _

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} [LocallySmall.{u} C]
  {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The stalk functors at a conservative family of points jointly reflect isomorphisms of sheaves
of modules. -/
private theorem jointlyReflectIsomorphisms_stalkFunctor {I : Type*} (Φ : I → Point.{u} J)
    (hΦ : (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints) :
    JointlyReflectIsomorphisms (fun i => stalkFunctor (Φ i) (R := R)) where
  isIso {M N} f _ := by
    rw [← isIso_iff_of_reflects_iso _ (toSheaf R),
      (hΦ.jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso_iff]
    rintro ⟨Ψ, hΨ⟩
    obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff _ Ψ).mp hΨ
    let G := forget₂ (ModuleCat.{u} (pointRing (Φ i) R)) AddCommGrpCat.{u}
    exact inferInstanceAs (IsIso (G.map ((stalkFunctor (Φ i) (R := R)).map f)))

variable {D : Type u₂} [Category.{v₂} D] [LocallySmall.{u} D]
  {K : GrothendieckTopology D} {F : C ⥤ D} [Functor.IsContinuous F J K]
  {R' : Sheaf K RingCat.{u}} [HasSheafify K AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R')
  [(pushforward.{u} φ).IsRightAdjoint] [(pullback.{u} φ).Additive]

-- Let `Ψ` be a conservative family of points of the target site of a pullback of sheaves of
-- modules, and let `Φ` be the family of the images of these points. The pullback preserves
-- quasi-isomorphisms between bounded above complexes whose terms have projective stalks at the
-- points `Φ`.
theorem quasiIso_pullback_map_of_projective_stalks {I : Type*} (Φ : I → Point.{u} J)
    (Ψ : I → Point.{u} K) (β : ∀ i, (Φ i).fiber ≅ F ⋙ (Ψ i).fiber)
    (hΨ : (ObjectProperty.ofObj Ψ).IsConservativeFamilyOfPoints)
    {M N : CochainComplex (SheafOfModules.{u} R) ℤ} (f : M ⟶ N) (n : ℤ)
    [M.IsStrictlyLE n] [N.IsStrictlyLE n]
    (hM : ∀ i j, Projective ((stalkFunctor (Φ i) (R := R)).obj (M.X j)))
    (hN : ∀ i j, Projective ((stalkFunctor (Φ i) (R := R)).obj (N.X j))) [QuasiIso f] :
    QuasiIso (((pullback φ).mapHomologicalComplex (.up ℤ)).map f) := by
  apply quasiIso_of_jointlyReflectIsomorphisms
    (jointlyReflectIsomorphisms_stalkFunctor (R := R') Ψ hΨ)
  intro i
  let G := (stalkFunctor (Φ i) (R := R)).mapHomologicalComplex (.up ℤ)
  have hM' (j : ℤ) : Projective ((G.obj M).X j) := hM i j
  have hN' (j : ℤ) : Projective ((G.obj N).X j) := hN i j
  have : CochainComplex.IsStrictlyLE (G.obj M) n := by dsimp only [G]; infer_instance
  have : CochainComplex.IsStrictlyLE (G.obj N) n := by dsimp only [G]; infer_instance
  have : CochainComplex.IsKProjective (G.obj M) := CochainComplex.isKProjective_of_projective _ n
  have : CochainComplex.IsKProjective (G.obj N) := CochainComplex.isKProjective_of_projective _ n
  obtain ⟨e, he⟩ := (CochainComplex.IsKProjective.quasiIso_iff (G.map f)).1
    (inferInstanceAs (QuasiIso (((stalkFunctor (Φ i) (R := R)).mapHomologicalComplex
      (.up ℤ)).map f)))
  let E := ModuleCat.induceScalars.{u, u, u} (pointRingMap φ (β i)).hom
  have h : QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map (G.map f)) := by
    rw [← he]
    exact (E.mapHomotopyEquiv e).quasiIso_hom
  let γ : (pullback φ).mapHomologicalComplex (.up ℤ) ⋙
      (stalkFunctor (Ψ i) (R := R')).mapHomologicalComplex (.up ℤ) ≅
        G ⋙ E.mapHomologicalComplex (.up ℤ) :=
    Functor.mapHomologicalComplexCompIso (pullbackCompStalkIso φ (β i)) (.up ℤ) ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).symm
  exact quasiIso_of_arrow_mk_iso (hφ := h) _ _
    (((Functor.mapArrowFunctor _ _).mapIso γ).app (Arrow.mk f)).symm

end SheafOfModules
