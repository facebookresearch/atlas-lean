/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.LeftDerived.ResolutionComparison
import MathlibExt.CategoryTheory.Abelian.LeftDerived.ZeroNaturality
import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-!
# Actual source changes and degree-zero comparison values

The source functor doubles an integer module and doubles both components of
a module map. Its explicit self-adjunction proves preservation of finite
limits and colimits; its actual epimorphism preservation proves preservation
of projective objects. The source resolution of the integers is mapped by
this functor before the left-derived source-change comparison is used.

The input `(1,0)` is put into the native zero-differential homology class of
that mapped resolution. Components and both routes of the public naturality
square are evaluated with a nonidentity integer map. Separate cases use the
left postcomposition comparison and a bifunctor with a nonadditive parameter
category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.ResolutionComparisonFunctorValues

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ

private def doubledModules : C ⥤ C where
  obj M := @ModuleCat.of ℤ inferInstance (M × M) inferInstance Prod.instModule
  map {X Y} f :=
    @ModuleCat.ofHom ℤ inferInstance (X × X) (Y × Y) inferInstance Prod.instModule
      inferInstance Prod.instModule (f.hom.prodMap f.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro x
    rfl

private instance doubledModules_additive : doubledModules.Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro x
    rfl

private def doubledHomEquiv (M N : C) :
    (doubledModules.obj M ⟶ N) ≃ (M ⟶ doubledModules.obj N) where
  toFun f := @ModuleCat.ofHom ℤ inferInstance M (N × N) inferInstance M.isModule
    inferInstance Prod.instModule
    ((f.hom.comp (LinearMap.inl ℤ M M)).prod (f.hom.comp (LinearMap.inr ℤ M M)))
  invFun g := @ModuleCat.ofHom ℤ inferInstance (M × M) N inferInstance Prod.instModule
    inferInstance N.isModule
    (((LinearMap.fst ℤ N N).comp g.hom).coprod ((LinearMap.snd ℤ N N).comp g.hom))
  left_inv f := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro x
    rcases x with ⟨x, y⟩
    change f.hom ((x, 0) : doubledModules.obj M) +
      f.hom ((0, y) : doubledModules.obj M) = f.hom ((x, y) : doubledModules.obj M)
    have hp : ((x, 0) : doubledModules.obj M) + ((0, y) : doubledModules.obj M) =
        ((x, y) : doubledModules.obj M) := by
      change (x + 0, 0 + y) = (x, y)
      exact Prod.ext (add_zero x) (zero_add y)
    exact (f.hom.map_add ((x, 0) : doubledModules.obj M)
      ((0, y) : doubledModules.obj M)).symm.trans
        (congrArg (fun z : doubledModules.obj M => f.hom z) hp)
  right_inv g := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro x
    change ((g.hom x).1 + (g.hom 0).2, (g.hom 0).1 + (g.hom x).2) = g.hom x
    have hz : (g.hom (0 : M) : N × N) = (0, 0) := g.hom.map_zero
    have hz₁ : (g.hom (0 : M)).1 = (0 : N) :=
      congrArg (fun z : N × N => z.1) hz
    have hz₂ : (g.hom (0 : M)).2 = (0 : N) :=
      congrArg (fun z : N × N => z.2) hz
    exact Prod.ext
      ((congrArg (fun z : N => (g.hom x).1 + z) hz₂).trans (add_zero _))
      ((congrArg (fun z : N => z + (g.hom x).2) hz₁).trans (zero_add _))

private def doubledAdjunction : doubledModules ⊣ doubledModules :=
  Adjunction.mkOfHomEquiv
    { homEquiv := doubledHomEquiv
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        apply ModuleCat.hom_ext
        apply DFunLike.ext
        intro x
        rfl
      homEquiv_naturality_right := by
        intro M N N' f g
        apply ModuleCat.hom_ext
        apply DFunLike.ext
        intro x
        rfl }

private instance doubledModules_leftAdjoint : doubledModules.IsLeftAdjoint :=
  doubledAdjunction.isLeftAdjoint

private instance doubledModules_rightAdjoint : doubledModules.IsRightAdjoint :=
  doubledAdjunction.isRightAdjoint

private instance doubledModules_preservesFiniteLimits : PreservesFiniteLimits doubledModules := by
  infer_instance

private instance doubledModules_preservesFiniteColimits :
    PreservesFiniteColimits doubledModules := by
  infer_instance

private instance doubledModules_preservesHomology : doubledModules.PreservesHomology := by
  infer_instance

private instance doubledModules_preservesEpimorphisms : doubledModules.PreservesEpimorphisms where
  preserves {M N} f _ := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    have hf : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp inferInstance
    rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := hf x
    obtain ⟨b, hb⟩ := hf y
    exact ⟨(a, b), Prod.ext ha hb⟩

private instance doubledModules_preservesProjectives : doubledModules.PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms doubledAdjunction

private abbrev L : C ⥤ C := 𝟭 C
private abbrev P : ProjectiveResolution Z := ProjectiveResolution.self Z
private abbrev mappedP : ProjectiveResolution (doubledModules.obj Z) :=
  doubledModules.mapProjectiveResolution P
private abbrev sourceComplex :=
  ((doubledModules ⋙ L).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
private abbrev targetComplex :=
  (L.mapHomologicalComplex (ComplexShape.down ℕ)).obj mappedP.complex

private theorem sourceComplex_zero (i j : ℕ) : sourceComplex.d i j = 0 := by
  have h : P.complex.d i j = 0 := by
    change ((HomologicalComplex.single C (ComplexShape.down ℕ) 0).obj Z).d i j = 0
    exact HomologicalComplex.single_obj_d (V := C) (c := ComplexShape.down ℕ) 0 Z i j
  change (doubledModules ⋙ L).map (P.complex.d i j) = 0
  exact (congrArg (fun f : P.complex.X i ⟶ P.complex.X j =>
    (doubledModules ⋙ L).map f) h).trans
      ((doubledModules ⋙ L).map_zero (P.complex.X i) (P.complex.X j))

private theorem targetComplex_zero (i j : ℕ) : targetComplex.d i j = 0 := by
  change (doubledModules ⋙ L).map (P.complex.d i j) = 0
  exact sourceComplex_zero i j

private abbrev sourceChart : sourceComplex.homology 0 ≅ doubledModules.obj Z :=
  zeroDifferentialHomologyIso sourceComplex 0 sourceComplex_zero
private abbrev targetChart : targetComplex.homology 0 ≅ doubledModules.obj Z :=
  zeroDifferentialHomologyIso targetComplex 0 targetComplex_zero
private abbrev sourceClass : doubledModules.obj Z ⟶ sourceComplex.homology 0 :=
  zeroDifferentialClassMap sourceComplex 0 sourceComplex_zero
private abbrev sourceResolutionIso : ((doubledModules ⋙ L).leftDerived 0).obj Z ≅
    sourceComplex.homology 0 := P.isoLeftDerivedObj (doubledModules ⋙ L) 0
private abbrev targetResolutionIso : (L.leftDerived 0).obj (doubledModules.obj Z) ≅
    targetComplex.homology 0 := mappedP.isoLeftDerivedObj L 0

private abbrev sourceInput : doubledModules.obj Z ⟶
    ((doubledModules ⋙ L).leftDerived 0).obj Z :=
  sourceClass ≫ sourceResolutionIso.inv

private abbrev targetDecoder : (L.leftDerived 0).obj (doubledModules.obj Z) ⟶
    doubledModules.obj Z :=
  targetResolutionIso.hom ≫ targetChart.hom

private abbrev precomp : ((doubledModules ⋙ L).leftDerived 0).obj Z ≅
    (L.leftDerived 0).obj (doubledModules.obj Z) :=
  doubledModules.leftDerivedPrecompIsoWithResolution L 0 P
private abbrev compositionDictionary : targetComplex ≅ sourceComplex :=
  (Functor.mapHomologicalComplexCompIso (F := doubledModules) (G := L)
    (Iso.refl (doubledModules ⋙ L)) (ComplexShape.down ℕ)).app P.complex

private theorem compositionDictionary_zero : compositionDictionary.inv.f 0 =
    𝟙 (doubledModules.obj Z) := by
  change (compositionDictionary.inv.f 0 : doubledModules.obj Z ⟶ doubledModules.obj Z) = 𝟙 _
  rfl

private theorem precomp_decode : precomp.hom ≫ targetDecoder =
    sourceResolutionIso.hom ≫ sourceChart.hom := by
  have hchart : HomologicalComplex.homologyMap compositionDictionary.inv 0 ≫ targetChart.hom =
      sourceChart.hom ≫
        (compositionDictionary.inv.f 0 : doubledModules.obj Z ⟶ doubledModules.obj Z) :=
    zeroDifferentialHomologyIso_naturality compositionDictionary.inv 0
      sourceComplex_zero targetComplex_zero
  have hdecode : HomologicalComplex.homologyMap compositionDictionary.inv 0 ≫
      targetChart.hom = sourceChart.hom :=
    hchart.trans ((congrArg
      (fun f : doubledModules.obj Z ⟶ doubledModules.obj Z => sourceChart.hom ≫ f)
      compositionDictionary_zero).trans (Category.comp_id sourceChart.hom))
  change (sourceResolutionIso.hom ≫
      HomologicalComplex.homologyMap compositionDictionary.inv 0 ≫
      targetResolutionIso.inv) ≫ (targetResolutionIso.hom ≫ targetChart.hom) = _
  calc
    _ = sourceResolutionIso.hom ≫
        (HomologicalComplex.homologyMap compositionDictionary.inv 0 ≫ targetChart.hom) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = sourceResolutionIso.hom ≫ sourceChart.hom :=
      congrArg (fun f : sourceComplex.homology 0 ⟶ doubledModules.obj Z =>
        sourceResolutionIso.hom ≫ f) hdecode

private theorem precomp_input_value : sourceInput ≫ precomp.hom ≫ targetDecoder =
    𝟙 (doubledModules.obj Z) := by
  rw [precomp_decode]
  change (sourceClass ≫ sourceResolutionIso.inv) ≫
    (sourceResolutionIso.hom ≫ sourceChart.hom) = _
  calc
    _ = sourceClass ≫ sourceChart.hom := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = 𝟙 _ := zeroDifferentialClassMap_homologyIso sourceComplex 0 sourceComplex_zero

private abbrev doubling : Z ⟶ Z := 𝟙 Z + 𝟙 Z
private abbrev sourceLift : ProjectiveResolution.Hom P P doubling :=
  ProjectiveResolution.liftHom doubling P P
private abbrev mappedLift := doubledModules.mapProjectiveResolutionHom sourceLift
private abbrev sourceAction :=
  ((doubledModules ⋙ L).mapHomologicalComplex (ComplexShape.down ℕ)).map sourceLift.hom
private abbrev targetAction :=
  (L.mapHomologicalComplex (ComplexShape.down ℕ)).map mappedLift.hom

private theorem sourceLift_zero : sourceLift.hom.f 0 = doubling := by
  change (sourceLift.hom.f 0 : Z ⟶ Z) = doubling
  have h : (sourceLift.hom.f 0 : Z ⟶ Z) ≫ 𝟙 Z =
      𝟙 Z ≫ ((ChainComplex.single₀ C).map doubling).f 0 :=
    sourceLift.hom_f_zero_comp_π_f_zero
  exact (Category.comp_id (sourceLift.hom.f 0 : Z ⟶ Z)).symm.trans
    (h.trans ((congrArg (fun f : Z ⟶ Z => 𝟙 Z ≫ f)
      (ChainComplex.single₀_map_f_zero doubling)).trans (Category.id_comp doubling)))

private theorem sourceAction_zero : sourceAction.f 0 = doubledModules.map doubling := by
  change doubledModules.map (X := Z) (Y := Z) (sourceLift.hom.f 0 : Z ⟶ Z) = _
  exact congrArg (fun f : Z ⟶ Z => doubledModules.map (X := Z) (Y := Z) f) sourceLift_zero

private theorem targetAction_zero : targetAction.f 0 = doubledModules.map doubling := by
  change doubledModules.map (X := Z) (Y := Z) (sourceLift.hom.f 0 : Z ⟶ Z) = _
  exact congrArg (fun f : Z ⟶ Z => doubledModules.map (X := Z) (Y := Z) f) sourceLift_zero

private abbrev sourceDecoder : ((doubledModules ⋙ L).leftDerived 0).obj Z ⟶
    doubledModules.obj Z := sourceResolutionIso.hom ≫ sourceChart.hom

private theorem sourceInput_decode : sourceInput ≫ sourceDecoder =
    𝟙 (doubledModules.obj Z) := by
  change (sourceClass ≫ sourceResolutionIso.inv) ≫
    (sourceResolutionIso.hom ≫ sourceChart.hom) = _
  calc
    _ = sourceClass ≫ sourceChart.hom := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = 𝟙 _ := zeroDifferentialClassMap_homologyIso sourceComplex 0 sourceComplex_zero

private theorem sourceLift_comm : sourceLift.hom.f 0 ≫ P.π.f 0 =
    P.π.f 0 ≫ doubling :=
  sourceLift.hom_f_zero_comp_π_f_zero.trans
    (congrArg (fun f : Z ⟶ Z => P.π.f 0 ≫ f) (ChainComplex.single₀_map_f_zero doubling))

private theorem mappedLift_comm : mappedLift.hom.f 0 ≫ mappedP.π.f 0 =
    mappedP.π.f 0 ≫ doubledModules.map doubling :=
  mappedLift.hom_f_zero_comp_π_f_zero.trans
    (congrArg (fun g : doubledModules.obj Z ⟶ doubledModules.obj Z => mappedP.π.f 0 ≫ g)
      (ChainComplex.single₀_map_f_zero (doubledModules.map doubling)))

private theorem source_action_decode :
    ((doubledModules ⋙ L).leftDerived 0).map doubling ≫ sourceDecoder =
      sourceDecoder ≫ doubledModules.map doubling := by
  have hchart : HomologicalComplex.homologyMap sourceAction 0 ≫ sourceChart.hom =
      sourceChart.hom ≫ (sourceAction.f 0 : doubledModules.obj Z ⟶ doubledModules.obj Z) :=
    zeroDifferentialHomologyIso_naturality sourceAction 0 sourceComplex_zero sourceComplex_zero
  have hdecode : HomologicalComplex.homologyMap sourceAction 0 ≫ sourceChart.hom =
      sourceChart.hom ≫ doubledModules.map doubling :=
    hchart.trans (congrArg
      (fun f : doubledModules.obj Z ⟶ doubledModules.obj Z => sourceChart.hom ≫ f)
      sourceAction_zero)
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality doubling P P
    sourceLift.hom sourceLift_comm (doubledModules ⋙ L) 0
  change ((doubledModules ⋙ L).leftDerived 0).map doubling ≫ sourceResolutionIso.hom =
    sourceResolutionIso.hom ≫ HomologicalComplex.homologyMap sourceAction 0 at h
  change ((doubledModules ⋙ L).leftDerived 0).map doubling ≫
      sourceResolutionIso.hom ≫ sourceChart.hom =
    (sourceResolutionIso.hom ≫ sourceChart.hom) ≫ doubledModules.map doubling
  calc
    _ = (((doubledModules ⋙ L).leftDerived 0).map doubling ≫ sourceResolutionIso.hom) ≫
        sourceChart.hom := (Category.assoc _ _ _).symm
    _ = (sourceResolutionIso.hom ≫ HomologicalComplex.homologyMap sourceAction 0) ≫
        sourceChart.hom := congrArg
          (fun f : ((doubledModules ⋙ L).leftDerived 0).obj Z ⟶ sourceComplex.homology 0 =>
            f ≫ sourceChart.hom) h
    _ = sourceResolutionIso.hom ≫ (sourceChart.hom ≫ doubledModules.map doubling) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun f : sourceComplex.homology 0 ⟶ doubledModules.obj Z =>
          sourceResolutionIso.hom ≫ f) hdecode)
    _ = (sourceResolutionIso.hom ≫ sourceChart.hom) ≫ doubledModules.map doubling :=
      (Category.assoc _ _ _).symm

private theorem target_action_decode :
    (L.leftDerived 0).map (doubledModules.map doubling) ≫ targetDecoder =
      targetDecoder ≫ doubledModules.map doubling := by
  have hchart : HomologicalComplex.homologyMap targetAction 0 ≫ targetChart.hom =
      targetChart.hom ≫ (targetAction.f 0 : doubledModules.obj Z ⟶ doubledModules.obj Z) :=
    zeroDifferentialHomologyIso_naturality targetAction 0 targetComplex_zero targetComplex_zero
  have hdecode : HomologicalComplex.homologyMap targetAction 0 ≫ targetChart.hom =
      targetChart.hom ≫ doubledModules.map doubling :=
    hchart.trans (congrArg
      (fun f : doubledModules.obj Z ⟶ doubledModules.obj Z => targetChart.hom ≫ f)
      targetAction_zero)
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (doubledModules.map doubling) mappedP mappedP mappedLift.hom mappedLift_comm L 0
  change (L.leftDerived 0).map (doubledModules.map doubling) ≫ targetResolutionIso.hom =
    targetResolutionIso.hom ≫ HomologicalComplex.homologyMap targetAction 0 at h
  change (L.leftDerived 0).map (doubledModules.map doubling) ≫
      targetResolutionIso.hom ≫ targetChart.hom =
    (targetResolutionIso.hom ≫ targetChart.hom) ≫ doubledModules.map doubling
  calc
    _ = ((L.leftDerived 0).map (doubledModules.map doubling) ≫ targetResolutionIso.hom) ≫
        targetChart.hom := (Category.assoc _ _ _).symm
    _ = (targetResolutionIso.hom ≫ HomologicalComplex.homologyMap targetAction 0) ≫
        targetChart.hom := congrArg
          (fun f : (L.leftDerived 0).obj (doubledModules.obj Z) ⟶ targetComplex.homology 0 =>
            f ≫ targetChart.hom) h
    _ = targetResolutionIso.hom ≫ (targetChart.hom ≫ doubledModules.map doubling) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun f : targetComplex.homology 0 ⟶ doubledModules.obj Z =>
          targetResolutionIso.hom ≫ f) hdecode)
    _ = (targetResolutionIso.hom ≫ targetChart.hom) ≫ doubledModules.map doubling :=
      (Category.assoc _ _ _).symm

private theorem source_route : sourceInput ≫
    ((doubledModules ⋙ L).leftDerived 0).map doubling ≫ precomp.hom ≫ targetDecoder =
      doubledModules.map doubling := by
  rw [precomp_decode]
  change sourceInput ≫ ((doubledModules ⋙ L).leftDerived 0).map doubling ≫ sourceDecoder = _
  rw [source_action_decode, ← Category.assoc, sourceInput_decode, Category.id_comp]

private theorem mapped_route : sourceInput ≫ precomp.hom ≫
    (L.leftDerived 0).map (doubledModules.map doubling) ≫ targetDecoder =
      doubledModules.map doubling := by
  rw [target_action_decode, ← Category.assoc precomp.hom targetDecoder
    (doubledModules.map doubling), precomp_decode]
  change sourceInput ≫ sourceDecoder ≫ doubledModules.map doubling = _
  rw [← Category.assoc, sourceInput_decode, Category.id_comp]

private theorem doubled_doubling_value :
    (doubledModules.map doubling).hom ((1, 0) : ℤ × ℤ) = ((2, 0) : ℤ × ℤ) := by
  change ((1 : ℤ) + 1, (0 : ℤ) + 0) = (2, 0)
  rfl

example : (doubledModules.map doubling).hom ((1, 0) : ℤ × ℤ) = ((2, 0) : ℤ × ℤ) :=
  doubled_doubling_value

example : sourceLift.hom.f 0 = doubling := sourceLift_zero

example : mappedLift.hom.f 0 = doubledModules.map doubling := by
  change doubledModules.map (X := Z) (Y := Z) (sourceLift.hom.f 0 : Z ⟶ Z) = _
  exact congrArg (fun f : Z ⟶ Z => doubledModules.map (X := Z) (Y := Z) f) sourceLift_zero

example : (sourceInput ≫ precomp.hom ≫ targetDecoder).hom ((1, 0) : ℤ × ℤ) =
    ((1, 0) : ℤ × ℤ) :=
  congrArg (fun f : doubledModules.obj Z ⟶ doubledModules.obj Z =>
    f.hom ((1, 0) : ℤ × ℤ)) precomp_input_value

example : (sourceInput ≫ (doubledModules.leftDerivedPrecompIso L 0).hom.app Z ≫
    targetDecoder).hom ((1, 0) : ℤ × ℤ) = ((1, 0) : ℤ × ℤ) := by
  have h := doubledModules.leftDerivedPrecompIso_app L 0 P
  change (sourceInput ≫ ((doubledModules.leftDerivedPrecompIso L 0).app Z).hom ≫
    targetDecoder).hom ((1, 0) : ℤ × ℤ) = _
  rw [h]
  exact congrArg (fun f : doubledModules.obj Z ⟶ doubledModules.obj Z =>
    f.hom ((1, 0) : ℤ × ℤ)) precomp_input_value

example : ((doubledModules ⋙ L).leftDerived 0).map doubling ≫ precomp.hom =
    precomp.hom ≫ (L.leftDerived 0).map (doubledModules.map doubling) :=
  doubledModules.leftDerivedPrecompIsoWithResolution_naturality L 0 doubling P P

example : (sourceInput ≫ ((doubledModules ⋙ L).leftDerived 0).map doubling ≫
    precomp.hom ≫ targetDecoder).hom ((1, 0) : ℤ × ℤ) = ((2, 0) : ℤ × ℤ) :=
  (congrArg (fun f : doubledModules.obj Z ⟶ doubledModules.obj Z =>
    f.hom ((1, 0) : ℤ × ℤ)) source_route).trans doubled_doubling_value

example : (sourceInput ≫ precomp.hom ≫
    (L.leftDerived 0).map (doubledModules.map doubling) ≫ targetDecoder).hom
      ((1, 0) : ℤ × ℤ) = ((2, 0) : ℤ × ℤ) :=
  (congrArg (fun f : doubledModules.obj Z ⟶ doubledModules.obj Z =>
    f.hom ((1, 0) : ℤ × ℤ)) mapped_route).trans doubled_doubling_value

private def resolutionChart {X : C} (Q : ProjectiveResolution X) : Q.complex.homology 0 ≅ X :=
  asIso (HomologicalComplex.homologyMap Q.π 0) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 X

private abbrev chosenP : ProjectiveResolution Z := projectiveResolution Z
private abbrev identityMappedP := L.mapProjectiveResolution chosenP
private abbrev chosenIdentityIso : (L.leftDerived 0).obj Z ≅
    ((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj chosenP.complex).homology 0 :=
  chosenP.isoLeftDerivedObj L 0
private abbrev chosenIdentityChart :
    ((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj chosenP.complex).homology 0 ≅ Z :=
  resolutionChart identityMappedP
private abbrev chosenCompositeIso : ((L ⋙ doubledModules).leftDerived 0).obj Z ≅
    (((L ⋙ doubledModules).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      chosenP.complex).homology 0 :=
  chosenP.isoLeftDerivedObj (L ⋙ doubledModules) 0
private abbrev chosenHomologyMap :
    (((L ⋙ doubledModules).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      chosenP.complex).homology 0 ≅
        doubledModules.obj (((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj
          chosenP.complex).homology 0) :=
  (HomologicalComplex.mapHomologyFunctorIso (c := ComplexShape.down ℕ) 0 doubledModules).app
    ((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj chosenP.complex)

private abbrev postcompInput : doubledModules.obj Z ⟶
    (L.leftDerived 0 ⋙ doubledModules).obj Z :=
  (doubledModules.mapIso chosenIdentityChart).inv ≫
    (doubledModules.mapIso chosenIdentityIso).inv

private abbrev postcompDecoder : ((L ⋙ doubledModules).leftDerived 0).obj Z ⟶
    doubledModules.obj Z :=
  chosenCompositeIso.hom ≫ chosenHomologyMap.hom ≫
    (doubledModules.mapIso chosenIdentityChart).hom

private theorem postcomp_input_decode : postcompInput ≫
    (L.leftDerivedCompIsoOfPreservesHomology doubledModules 0).hom.app Z ≫ postcompDecoder =
      𝟙 (doubledModules.obj Z) := by
  change ((doubledModules.mapIso chosenIdentityChart).inv ≫
      (doubledModules.mapIso chosenIdentityIso).inv) ≫
    ((doubledModules.mapIso chosenIdentityIso).hom ≫ chosenHomologyMap.inv ≫
      chosenCompositeIso.inv) ≫
    (chosenCompositeIso.hom ≫ chosenHomologyMap.hom ≫
      (doubledModules.mapIso chosenIdentityChart).hom) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

example : (postcompInput ≫ (L.leftDerivedCompIsoOfPreservesHomology doubledModules 0).hom.app Z ≫
    postcompDecoder).hom ((1, 0) : ℤ × ℤ) = ((1, 0) : ℤ × ℤ) :=
  congrArg (fun f : doubledModules.obj Z ⟶ doubledModules.obj Z =>
    f.hom ((1, 0) : ℤ × ℤ)) postcomp_input_decode

/-- The parameter is a type, so no additive or abelian structure is available on its category. -/
private abbrev bifunctor : C ⥤ Type 0 ⥤ C := doubledModules ⋙ Functor.const (Type 0)

private instance bifunctor_partial_additive (Y : Type 0) : (bifunctor.flip.obj Y).Additive := by
  change doubledModules.Additive
  infer_instance

private instance bifunctor_partial_colimits (Y : Type 0) :
    PreservesFiniteColimits (bifunctor.flip.obj Y) := by
  change PreservesFiniteColimits doubledModules
  infer_instance

private abbrev bifunctorInput : doubledModules.obj Z ⟶
    ((bifunctor.leftDerivedBifunctor 0).obj Z).obj (Fin 5) :=
  ((bifunctor.flip.obj (Fin 5)).leftDerivedZeroIsoSelf.app Z).inv

example : (((bifunctor.leftDerivedBifunctorZeroIsoSelf).hom.app Z).app (Fin 5))
    (bifunctorInput ((1, 0) : ℤ × ℤ)) = ((1, 0) : ℤ × ℤ) := by
  rw [Functor.leftDerivedBifunctorZeroIsoSelf_hom_app]
  exact ConcreteCategory.congr_hom
    (((bifunctor.flip.obj (Fin 5)).leftDerivedZeroIsoSelf.app Z).inv_hom_id)
      ((1, 0) : ℤ × ℤ)

#print axioms doubledAdjunction
#print axioms precomp_decode
#print axioms source_route
#print axioms mapped_route
#print axioms postcomp_input_decode

end MathlibExtTest.ResolutionComparisonFunctorValues
