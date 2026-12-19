/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.CategoryTheory.Abelian.RightDerived.FunctorialInjectiveSingle
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.Tactic.NormNum

/-!
# Actual unbounded functorial injective models over the rational field

Every rational module is injective by the native semisimple-ring theorem.
The inclusion of injective objects is therefore an equivalence; its induced
cochain equivalence gives an actual functorial injective replacement and a
natural quasi-isomorphism. The forgetful functor to abelian groups has ordinary
right-derived values zero in every positive degree.

A rational coefficient is placed in every nonpositive degree with zero
differentials. Its cohomology is unbounded below. The native total-derived
functor constructed from these model data has upper bound zero. The tested
comparison agrees with the actual resolution map on the nonzero derived unit
and on a multiplication-by-three cochain map. No site dimension estimate or
unproved K-injective replacement factory is asserted.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace MathlibExtTest.FunctorialInjectiveModel

private abbrev C := ModuleCat.{0} ℚ
private abbrev D := AddCommGrpCat.{0}
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev F : C ⥤ D := forget₂ C D

private instance : HasDerivedCategory C := HasDerivedCategory.standard C
private instance : HasDerivedCategory D := HasDerivedCategory.standard D

private instance (X : C) : Injective X := by
  letI : Module.Injective ℚ X := Module.injective_of_isSemisimpleRing ℚ X
  exact Module.injective_object_of_injective_module ℚ X

private instance : (InjectiveObject.ι C).EssSurj where
  mem_essImage X := ⟨⟨X, inferInstance⟩, ⟨Iso.refl X⟩⟩

private instance : (InjectiveObject.ι C).IsEquivalence where

private abbrev E : InjectiveObject C ≌ C := (InjectiveObject.ι C).asEquivalence
private abbrev EC := E.mapHomologicalComplex (ComplexShape.up ℤ)
private abbrev B := (InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)
private abbrev ρ : CochainComplex C ℤ ⥤ CochainComplex (InjectiveObject C) ℤ := EC.inverse
private abbrev ι : 𝟭 (CochainComplex C ℤ) ⟶ ρ ⋙ B := EC.counitIso.inv

private lemma resolution_quasiIso (K : CochainComplex C ℤ) : QuasiIso (ι.app K) := by
  haveI : IsIso (ι.app K) := by dsimp only [ι]; infer_instance
  exact quasiIso_of_isIso _

private lemma finite_dimension : FunctorFamily.VanishesAbove F.rightDerived 0 := by
  intro p hp X
  cases p with
  | zero => omega
  | succ p => exact F.isZero_rightDerived_obj_injective_succ p X

private abbrev G := F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
private abbrev W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

private instance : G.HasRightDerivedFunctor W :=
  F.hasRightDerivedFunctor_of_functorialInjectiveResolutions 0 finite_dimension
    ρ ι resolution_quasiIso

private abbrev R : DerivedCategory C ⥤ DerivedCategory D :=
  G.totalRightDerived DerivedCategory.Q W

private abbrev ε : G ⟶ DerivedCategory.Q ⋙ R :=
  G.totalRightDerivedUnit DerivedCategory.Q W

private abbrev e : DerivedCategory.Q ⋙ R ≅ (ρ ⋙ B) ⋙ G :=
  F.rightDerivedFunctorialInjectiveModelIso 0 finite_dimension ρ ι resolution_quasiIso R ε

private abbrev term (i : ℤ) : C := if i ≤ 0 then Q else 0
private abbrev K : CochainComplex C ℤ :=
  CochainComplex.of term (fun _ => 0) (by intro i; simp)

private lemma upper : K.IsLE 0 := by
  apply (CochainComplex.isLE_iff K 0).2
  intro i hi
  have hz : IsZero (K.X i) := by
    change IsZero (term i)
    rw [term, if_neg (not_le.mpr hi)]
    exact isZero_zero C
  exact ShortComplex.exact_of_isZero_X₂ (K.sc i) hz

private def zeroData (i : ℤ) : (K.sc i).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofZeros (K.sc i)
    (by
      change K.d ((ComplexShape.up ℤ).prev i) i = 0
      simp [K, CochainComplex.of.d])
    (by
      change K.d i ((ComplexShape.up ℤ).next i) = 0
      simp [K, CochainComplex.of.d])

private lemma rational_nonzero : ¬ IsZero Q := by
  intro h
  have hv := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) (h.eq_of_src (𝟙 Q) 0)
  change (1 : ℚ) = 0 at hv
  exact one_ne_zero hv

private lemma homology_nonzero (i : ℤ) (hi : i ≤ 0) : ¬ IsZero (K.homology i) := by
  intro h
  have hx : IsZero (K.X i) := (zeroData i).homologyIso.isZero_iff.mp h
  change IsZero (term i) at hx
  rw [term, if_pos hi] at hx
  exact rational_nonzero hx

private lemma not_bounded_below (a : ℤ) : ¬ K.IsGE a := by
  intro h
  letI := h
  let i : ℤ := min (a - 1) 0
  have hi : i < a := by dsimp only [i]; omega
  exact homology_nonzero i (by dsimp only [i]; omega) (K.isZero_of_isGE a i hi)

private lemma sections_nonzero : ¬ IsZero (G.obj K) := by
  intro h
  let FK : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let data : (FK.sc 0).LeftHomologyData :=
    ShortComplex.LeftHomologyData.ofZeros (FK.sc 0)
      (by
        change F.map (K.d ((ComplexShape.up ℤ).prev 0) 0) = 0
        have hd : K.d ((ComplexShape.up ℤ).prev 0) 0 = 0 := by
          simp [K, CochainComplex.of.d]
        exact (congrArg F.map hd).trans (F.map_zero _ _))
      (by
        change F.map (K.d 0 ((ComplexShape.up ℤ).next 0)) = 0
        have hd : K.d 0 ((ComplexShape.up ℤ).next 0) = 0 := by
          simp [K, CochainComplex.of.d]
        exact (congrArg F.map hd).trans (F.map_zero _ _))
  let ec : FK.homology 0 ≅ AddCommGrpCat.of ℚ := data.homologyIso
  let eh : (DerivedCategory.homologyFunctor D 0).obj (G.obj K) ≅ FK.homology 0 :=
    (DerivedCategory.homologyFunctorFactors D 0).app FK
  have hQ := (eh ≪≫ ec).isZero_iff.mp
    ((DerivedCategory.homologyFunctor D 0).map_isZero h)
  have hv := congrArg (fun f : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of ℚ => f.hom (1 : ℚ))
    (hQ.eq_of_src (𝟙 _) 0)
  change (1 : ℚ) = 0 at hv
  exact one_ne_zero hv

private def triple : K ⟶ K where
  f i := (3 : ℤ) • 𝟙 (K.X i)
  comm' i j _ := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id]

/-- The actual native total-derived functor has upper bound zero on an
input whose cohomology has no lower bound. -/
example : (R.obj (DerivedCategory.Q.obj K)).IsLE 0 ∧
    (∀ a : ℤ, ¬ K.IsGE a) := by
  refine ⟨?_, not_bounded_below⟩
  have hK : (DerivedCategory.Q.obj K).IsLE 0 :=
    (DerivedCategory.isLE_Q_obj_iff K 0).2 upper
  simpa only [Int.natCast_zero, add_zero] using
    F.isLE_rightDerived_of_functorialInjectiveResolutions 0 finite_dimension
      ρ ι resolution_quasiIso R ε (DerivedCategory.Q.obj K) 0 hK

/-- The derived-unit comparison is the actual resolution map and is nonzero. -/
example : ε.app K ≫ e.hom.app K = G.map (ι.app K) ∧ ε.app K ≠ 0 := by
  have h := F.rightDerivedFunctorialInjectiveModelIso_unit_app 0 finite_dimension
    ρ ι resolution_quasiIso R ε K
  refine ⟨h, ?_⟩
  intro hz
  have hmap : G.map (ι.app K) = 0 := by
    simpa only [hz, zero_comp] using h.symm
  haveI : IsIso (ι.app K) := by dsimp only [ι]; infer_instance
  haveI : IsIso (G.map (ι.app K)) := inferInstance
  have hid : 𝟙 (G.obj K) = 0 := by
    calc
      _ = G.map (ι.app K) ≫ inv (G.map (ι.app K)) := (IsIso.hom_inv_id _).symm
      _ = 0 :=
        (congrArg (fun z => z ≫ inv (G.map (ι.app K))) hmap).trans
          (zero_comp (f := inv (G.map (ι.app K))))
  exact sections_nonzero ((IsZero.iff_id_eq_zero _).2 hid)

/-- The comparison also retains the actual nonidentity multiplication map. -/
example :
    ε.app K ≫ R.map (DerivedCategory.Q.map triple) ≫ e.hom.app K =
      G.map triple ≫ G.map (ι.app K) ∧
      (triple.f 0).hom (1 : ℚ) = (3 : ℚ) := by
  have hn : G.map triple ≫ ε.app K =
      ε.app K ≫ R.map (DerivedCategory.Q.map triple) := ε.naturality triple
  constructor
  · calc
      _ = (G.map triple ≫ ε.app K) ≫ e.hom.app K :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun z => z ≫ e.hom.app K) hn.symm)
      _ = G.map triple ≫ (ε.app K ≫ e.hom.app K) := Category.assoc _ _ _
      _ = G.map triple ≫ G.map (ι.app K) := by
        rw [F.rightDerivedFunctorialInjectiveModelIso_unit_app 0 finite_dimension
          ρ ι resolution_quasiIso R ε K]
  · change (3 : ℤ) • (1 : ℚ) = (3 : ℚ)
    norm_num

private abbrev coefficientResolution : InjectiveResolution Q := InjectiveResolution.self Q
private abbrev zeroComparison :
    (DerivedCategory.homologyFunctor D 0).obj
      (R.obj ((DerivedCategory.singleFunctor C 0).obj Q)) ≅ F.obj Q :=
  F.rightDerivedSingleZeroIsoOfResolution 0 finite_dimension ρ ι resolution_quasiIso
    R ε coefficientResolution

private abbrev zeroUnit : F.obj Q ⟶
    (DerivedCategory.homologyFunctor D 0).obj
      (R.obj ((DerivedCategory.singleFunctor C 0).obj Q)) :=
  F.rightDerivedSingleZeroUnit R ε Q

private lemma zeroUnit_read : zeroUnit ≫ zeroComparison.hom = 𝟙 (F.obj Q) := by
  have h : zeroComparison.inv = zeroUnit :=
    F.rightDerivedSingleZeroIsoOfResolution_inv 0 finite_dimension
      ρ ι resolution_quasiIso R ε coefficientResolution
  exact (congrArg (fun z => z ≫ zeroComparison.hom) h.symm).trans
    zeroComparison.inv_hom_id

/-- An independently chosen coefficient `1` is carried by the actual
degree-zero unit to the cohomology class decoded as `1`. -/
example : (zeroUnit ≫ zeroComparison.hom).hom (1 : ℚ) = (1 : ℚ) := by
  rw [zeroUnit_read]
  rfl

private abbrev threeCoefficient : Q ⟶ Q := ModuleCat.ofHom ((3 : ℚ) • LinearMap.id)

private def coefficientHom : coefficientResolution.Hom coefficientResolution threeCoefficient where
  hom := (CochainComplex.single₀ C).map threeCoefficient
  ι_f_zero_comp_hom_f_zero := by
    simp [coefficientResolution, InjectiveResolution.self]

private lemma zeroComparison_naturality :
    (DerivedCategory.homologyFunctor D 0).map
        (R.map ((DerivedCategory.singleFunctor C 0).map threeCoefficient)) ≫
      zeroComparison.hom = zeroComparison.hom ≫ F.map threeCoefficient := by
  have h : (DerivedCategory.homologyFunctor D 0).map
      (R.map ((DerivedCategory.singleFunctor C 0).map threeCoefficient)) ≫
        (F.rightDerivedSingleIsoOfResolution 0 finite_dimension ρ ι resolution_quasiIso
          R ε coefficientResolution 0).hom =
      (F.rightDerivedSingleIsoOfResolution 0 finite_dimension ρ ι resolution_quasiIso
          R ε coefficientResolution 0).hom ≫ (F.rightDerived 0).map threeCoefficient :=
    F.rightDerivedSingleIsoOfResolution_naturality 0 finite_dimension
      ρ ι resolution_quasiIso R ε coefficientResolution coefficientResolution
      threeCoefficient coefficientHom 0
  have hs := F.rightDerivedZeroIsoSelf.hom.naturality threeCoefficient
  change (DerivedCategory.homologyFunctor D 0).map
      (R.map ((DerivedCategory.singleFunctor C 0).map threeCoefficient)) ≫
        ((F.rightDerivedSingleIsoOfResolution 0 finite_dimension ρ ι resolution_quasiIso
          R ε coefficientResolution 0).hom ≫ F.rightDerivedZeroIsoSelf.hom.app Q) = _
  calc
    _ = ((F.rightDerivedSingleIsoOfResolution 0 finite_dimension ρ ι resolution_quasiIso
          R ε coefficientResolution 0).hom ≫ (F.rightDerived 0).map threeCoefficient) ≫
        F.rightDerivedZeroIsoSelf.hom.app Q :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun z => z ≫ F.rightDerivedZeroIsoSelf.hom.app Q) h)
    _ = (F.rightDerivedSingleIsoOfResolution 0 finite_dimension ρ ι resolution_quasiIso
          R ε coefficientResolution 0).hom ≫
        (F.rightDerivedZeroIsoSelf.hom.app Q ≫ F.map threeCoefficient) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun z => (F.rightDerivedSingleIsoOfResolution 0 finite_dimension
          ρ ι resolution_quasiIso R ε coefficientResolution 0).hom ≫ z) hs)
    _ = _ := (Category.assoc _ _ _).symm

/-- The actual derived coefficient map multiplies the independently formed
unit class by `3` under the ordinary-cohomology comparison. -/
example :
    (zeroUnit ≫ (DerivedCategory.homologyFunctor D 0).map
      (R.map ((DerivedCategory.singleFunctor C 0).map threeCoefficient)) ≫
        zeroComparison.hom).hom (1 : ℚ) = (3 : ℚ) := by
  have h : zeroUnit ≫ (DerivedCategory.homologyFunctor D 0).map
      (R.map ((DerivedCategory.singleFunctor C 0).map threeCoefficient)) ≫
        zeroComparison.hom = F.map threeCoefficient := by
    calc
      _ = zeroUnit ≫ (zeroComparison.hom ≫ F.map threeCoefficient) := by
        rw [zeroComparison_naturality]
      _ = (zeroUnit ≫ zeroComparison.hom) ≫ F.map threeCoefficient :=
        (Category.assoc _ _ _).symm
      _ = F.map threeCoefficient := by rw [zeroUnit_read, Category.id_comp]
  rw [h]
  change (3 : ℚ) * 1 = 3
  norm_num

end MathlibExtTest.FunctorialInjectiveModel
