/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductLeftE1.CoefficientAugmentation
public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductLeftE1.RowHomology

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v u

namespace CategoryTheory.ProjectiveResolution

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem homologyComparisonId_hom (A : ChainComplex Cᵒᵖ ℤ) (q : ℤ) :
    (mapHomologyFunctorIso (c := cZ) q (𝟭 Cᵒᵖ)).hom.app A = 𝟙 (A.homology q) := by
  let S := A.sc q
  let e := S.mapCyclesIso (𝟭 Cᵒᵖ)
  let cyclesChart : S.cycles ⟶ S.cycles := e.hom
  let homologyChart : S.homology ⟶ S.homology := (S.mapHomologyIso (𝟭 Cᵒᵖ)).hom
  let π := S.homologyπ
  change homologyChart = 𝟙 S.homology
  have hc : cyclesChart ≫ S.iCycles = S.iCycles :=
    ShortComplex.mapCyclesIso_hom_iCycles S (𝟭 Cᵒᵖ)
  have hi : cyclesChart = 𝟙 S.cycles :=
    (cancel_mono S.iCycles).mp (hc.trans (Category.id_comp S.iCycles).symm)
  apply (cancel_epi π).mp
  have hπ : π ≫ homologyChart = cyclesChart ≫ π :=
    ShortComplex.homologyπ_comp_mapHomologyIso_hom S (𝟭 Cᵒᵖ)
  exact hπ.trans ((congrArg (fun f : S.cycles ⟶ S.cycles => f ≫ π) hi).trans
    ((Category.id_comp π).trans (Category.comp_id π).symm))

private theorem singleHomologyComparison_f_zero
    (A : ChainComplex Cᵒᵖ ℤ) (q : ℤ) :
    ((mapHomologyFunctorIso (c := cZ) q (ChainComplex.single₀ Cᵒᵖ)).hom.app A).f 0 =
      ((mapHomologyFunctorIso (c := cZ) q (HomologicalComplex.eval Cᵒᵖ cN 0)).inv.app
        (((ChainComplex.single₀ Cᵒᵖ).mapHomologicalComplex cZ).obj A)) ≫
      homologyMap (((singleCompEvalIsoSelf Cᵒᵖ cN 0).hom.mapHomologicalComplex cZ).app A) q := by
  let S := ChainComplex.single₀ Cᵒᵖ
  let E := HomologicalComplex.eval Cᵒᵖ cN 0
  let A' := (S.mapHomologicalComplex cZ).obj A
  let t : S ⋙ E ≅ 𝟭 Cᵒᵖ := singleCompEvalIsoSelf Cᵒᵖ cN 0
  let D := (E.mapHomologicalComplex cZ).obj A'
  let T : D ⟶ A := (t.hom.mapHomologicalComplex cZ).app A
  let eS := mapHomologyFunctorIso (c := cZ) q S
  let eE : D.homology q ≅ (A'.homology q).X 0 :=
    (mapHomologyFunctorIso (c := cZ) q E).app A'
  let eSE := mapHomologyFunctorIso (c := cZ) q (S ⋙ E)
  let chart : (A'.homology q).X 0 ⟶ A.homology q := (eS.hom.app A).f 0
  let compChart : D.homology q ⟶ A.homology q := eSE.hom.app A
  let idChart : A.homology q ⟶ A.homology q :=
    (mapHomologyFunctorIso (c := cZ) q (𝟭 Cᵒᵖ)).hom.app A
  let coordinate : A.homology q ⟶ A.homology q := t.hom.app (A.homology q)
  let tq := homologyMap T q
  have ht : coordinate = 𝟙 (A.homology q) := rfl
  have hi : idChart = 𝟙 (A.homology q) := homologyComparisonId_hom A q
  have he : tq ≫ idChart = compChart ≫ coordinate :=
    mapHomologyFunctorIso_naturality_transformation A q (S ⋙ E) (𝟭 Cᵒᵖ) t.hom
  have he' : tq = compChart := by
    calc
      tq = tq ≫ idChart :=
        ((congrArg (fun f : A.homology q ⟶ A.homology q => tq ≫ f) hi).trans
          (Category.comp_id tq)).symm
      _ = compChart ≫ coordinate := he
      _ = compChart :=
        (congrArg (fun f : A.homology q ⟶ A.homology q => compChart ≫ f) ht).trans
          (Category.comp_id compChart)
  have hcomp : compChart = eE.hom ≫ chart :=
    ShortComplex.mapHomologyIso_comp_hom (A.sc q) S E
  change chart = eE.inv ≫ tq
  apply (cancel_epi eE.hom).mp
  exact hcomp.symm.trans (he'.symm.trans (eE.hom_inv_id_assoc tq).symm)

/-- The degree-zero component of the actual homology augmentation is the
homology of the supplied augmentation, through the evaluation chart. -/
theorem coefficientHomologyResolutionAugmentation_f_zero
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) {A : ChainComplex Cᵒᵖ ℤ}
    (a : I.flip.X 0 ⟶ A) (ha : ∀ q : ℤ, (I.X q).d 1 0 ≫ a.f q = 0) (q : ℤ) :
    (coefficientHomologyResolutionAugmentation I a ha q).f 0 =
      (resolutionHomologyRowIso I q).hom.f 0 ≫ homologyMap a q := by
  let E := HomologicalComplex.eval Cᵒᵖ cN 0
  let S := ChainComplex.single₀ Cᵒᵖ
  let A' := (S.mapHomologicalComplex cZ).obj A
  let b : I ⟶ A' := resolutionAxisAugmentation I a ha
  let D := (E.mapHomologicalComplex cZ).obj A'
  let b₀ : I.flip.X 0 ⟶ D := (E.mapHomologicalComplex cZ).map b
  let t : D ⟶ A := ((singleCompEvalIsoSelf Cᵒᵖ cN 0).hom.mapHomologicalComplex cZ).app A
  let e := mapHomologyFunctorIso (c := cZ) q E
  have ht : b₀ ≫ t = a := by
    apply HomologicalComplex.hom_ext
    intro z
    let componentB : (I.X z).X 0 ⟶ A.X z := (b.f z).f 0
    let componentA : (I.X z).X 0 ⟶ A.X z := a.f z
    change componentB ≫ 𝟙 (A.X z) = componentA
    have h : componentB = componentA := resolutionAxisAugmentation_f_zero I a ha z
    exact (congrArg (fun f : (I.X z).X 0 ⟶ A.X z => f ≫ 𝟙 (A.X z)) h).trans
      (Category.comp_id componentA)
  let component := (homologyMap b q).f 0
  let chart : (A'.homology q).X 0 ⟶ A.homology q :=
    ((mapHomologyFunctorIso (c := cZ) q S).hom.app A).f 0
  let evalIn : (I.homology q).X 0 ⟶ (I.flip.X 0).homology q := e.inv.app I
  let evalOut : (A'.homology q).X 0 ⟶ D.homology q := e.inv.app A'
  let bq := homologyMap b₀ q
  let tq := homologyMap t q
  have hchart : chart = evalOut ≫ tq := singleHomologyComparison_f_zero A q
  have hb : component ≫ evalOut = evalIn ≫ bq := e.inv.naturality b
  have hcomp : bq ≫ tq = homologyMap a q :=
    (homologyMap_comp (φ := b₀) (ψ := t) (i := q)).symm.trans
      (congrArg (fun f : I.flip.X 0 ⟶ A => homologyMap f q) ht)
  change component ≫ chart = evalIn ≫ homologyMap a q
  calc
    component ≫ chart = component ≫ (evalOut ≫ tq) :=
      congrArg (fun f : (A'.homology q).X 0 ⟶ A.homology q => component ≫ f) hchart
    _ = (component ≫ evalOut) ≫ tq := (Category.assoc component evalOut tq).symm
    _ = (evalIn ≫ bq) ≫ tq :=
      congrArg (fun f : (I.homology q).X 0 ⟶ D.homology q => f ≫ tq) hb
    _ = evalIn ≫ (bq ≫ tq) := Category.assoc evalIn bq tq
    _ = evalIn ≫ homologyMap a q :=
      congrArg (fun f : (I.flip.X 0).homology q ⟶ A.homology q => evalIn ≫ f) hcomp

end CategoryTheory.ProjectiveResolution
