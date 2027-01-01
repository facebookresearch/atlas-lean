/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductLeftE1.TotalHomology

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v u

namespace CategoryTheory.ProjectiveResolution

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Canonical homology in the actual grouped double complex. -/
def groupedCoefficientHomologyIso (K : ChainComplex C ℕ)
    (hK : ∀ u, Projective (K.X u))
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) (q : ℤ) :
    (groupedHomWithCoefficients K I).homology q ≅ (groupedHomTotal K).obj (I.homology q) := by
  letI := groupedHomTotal_preservesHomology K hK
  exact (mapHomologyFunctorIso q (groupedHomTotal K)).app I

/-- Canonical homology in the double complex with the original coefficient. -/
def originalCoefficientHomologyIso (K : ChainComplex C ℕ)
    (hK : ∀ u, Projective (K.X u)) (A : ChainComplex Cᵒᵖ ℤ) (q : ℤ) :
    (projectiveHomWithCoefficients K A).homology q ≅
      (oppositeHomColumns K).obj (A.homology q) := by
  letI := oppositeHomColumns_preservesHomology K hK
  exact (mapHomologyFunctorIso q (oppositeHomColumns K)).app A

/-- In the actual homology row, augment to the original homology in resolution degree zero. -/
def coefficientHomologyResolutionAugmentation
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) {A : ChainComplex Cᵒᵖ ℤ}
    (a : I.flip.X 0 ⟶ A) (ha : ∀ q : ℤ, (I.X q).d 1 0 ≫ a.f q = 0) (q : ℤ) :
    I.homology q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q) :=
  homologyMap (resolutionAxisAugmentation I a ha) q ≫
    (mapHomologyFunctorIso q (ChainComplex.single₀ Cᵒᵖ)).hom.app A

/-- The fixed-row augmentation on the native v-first finite diagonal total. -/
def groupedFixedRowAugmentation (K : ChainComplex C ℕ)
    {Y : Cᵒᵖ} {J : ChainComplex Cᵒᵖ ℕ} (b : J ⟶ (ChainComplex.single₀ Cᵒᵖ).obj Y) :
    (groupedHomTotal K).obj J ⟶ (oppositeHomColumns K).obj Y :=
  (groupedHomTotal K).map b ≫ (groupedHomTotalSingleIso K).hom.app Y

/-- The native homology chart of a mapped augmentation followed by a functor comparison. -/
private theorem homologyMap_comp_augmentation_chart
    {D : Type*} {E : Type*} {F : Type*}
    [Category* D] [Category* E] [Category* F] [Abelian D] [Abelian E] [Abelian F]
    (S : D ⥤ E) (G : E ⥤ F) (H : D ⥤ F)
    [S.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    [S.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]
    (θ : S ⋙ G ≅ H) (A : HomologicalComplex D cZ) {I : HomologicalComplex E cZ}
    (b : I ⟶ (S.mapHomologicalComplex cZ).obj A) (q : ℤ) :
    homologyMap (((G.mapHomologicalComplex cZ).map b) ≫
          (Functor.mapHomologicalComplexCompIso θ cZ).hom.app A) q ≫
        (mapHomologyFunctorIso (c := cZ) q H).hom.app A =
      (mapHomologyFunctorIso (c := cZ) q G).hom.app I ≫
        (G.map (homologyMap b q ≫ (mapHomologyFunctorIso (c := cZ) q S).hom.app A) ≫
          θ.hom.app (A.homology q)) := by
  letI : (S ⋙ G).PreservesHomology := Functor.preservesHomology_of_map_exact (S ⋙ G) (by
    intro U hU
    change ((U.map S).map G).Exact
    exact (hU.map S).map G)
  let M := (S.mapHomologicalComplex cZ).obj A
  let eH := mapHomologyFunctorIso (c := cZ) q H
  let eG := mapHomologyFunctorIso (c := cZ) q G
  let eS := mapHomologyFunctorIso (c := cZ) q S
  let eSG := mapHomologyFunctorIso (c := cZ) q (S ⋙ G)
  let GI := (G.mapHomologicalComplex cZ).obj I
  let GM := (G.mapHomologicalComplex cZ).obj M
  let HA := (H.mapHomologicalComplex cZ).obj A
  let g : GI ⟶ GM := (G.mapHomologicalComplex cZ).map b
  let t : GM ⟶ HA := (Functor.mapHomologicalComplexCompIso θ cZ).hom.app A
  let gq := homologyMap g q
  let tq := homologyMap t q
  let bq := homologyMap b q
  let sourceChart : GI.homology q ⟶ G.obj (I.homology q) := eG.hom.app I
  let middleChart : GM.homology q ⟶ G.obj (M.homology q) := eG.hom.app M
  let targetChart : HA.homology q ⟶ H.obj (A.homology q) := eH.hom.app A
  let singleChart : M.homology q ⟶ S.obj (A.homology q) := eS.hom.app A
  let compChart : GM.homology q ⟶ G.obj (S.obj (A.homology q)) := eSG.hom.app A
  let finalMap := θ.hom.app (A.homology q)
  have hb : gq ≫ middleChart = sourceChart ≫ G.map bq :=
    eG.hom.naturality b
  have hc : compChart = middleChart ≫ G.map singleChart :=
    ShortComplex.mapHomologyIso_comp_hom (A.sc q) S G
  have ht : tq ≫ targetChart = compChart ≫ finalMap :=
    mapHomologyFunctorIso_naturality_transformation A q (S ⋙ G) H θ.hom
  change homologyMap (g ≫ t) q ≫ targetChart =
    sourceChart ≫ (G.map (bq ≫ singleChart) ≫ finalMap)
  calc
    homologyMap (g ≫ t) q ≫ targetChart = gq ≫ (tq ≫ targetChart) :=
      (congrArg (fun w : GI.homology q ⟶ HA.homology q => w ≫ targetChart)
        (homologyMap_comp (φ := g) (ψ := t) (i := q))).trans (Category.assoc gq tq targetChart)
    _ = gq ≫ (compChart ≫ finalMap) :=
      congrArg (fun w : GM.homology q ⟶ H.obj (A.homology q) => gq ≫ w) ht
    _ = gq ≫ ((middleChart ≫ G.map singleChart) ≫ finalMap) :=
      congrArg (fun w : GM.homology q ⟶ G.obj (S.obj (A.homology q)) =>
        gq ≫ (w ≫ finalMap)) hc
    _ = (gq ≫ middleChart) ≫ (G.map singleChart ≫ finalMap) :=
      (congrArg (fun w : GM.homology q ⟶ H.obj (A.homology q) => gq ≫ w)
        (Category.assoc middleChart (G.map singleChart) finalMap)).trans
          (Category.assoc gq middleChart (G.map singleChart ≫ finalMap)).symm
    _ = (sourceChart ≫ G.map bq) ≫ (G.map singleChart ≫ finalMap) :=
      congrArg (fun w : GI.homology q ⟶ G.obj (M.homology q) =>
        w ≫ (G.map singleChart ≫ finalMap)) hb
    _ = sourceChart ≫ ((G.map bq ≫ G.map singleChart) ≫ finalMap) :=
      (Category.assoc sourceChart (G.map bq) (G.map singleChart ≫ finalMap)).trans
        (congrArg (fun w : G.obj (I.homology q) ⟶ H.obj (A.homology q) => sourceChart ≫ w)
          (Category.assoc (G.map bq) (G.map singleChart) finalMap).symm)
    _ = sourceChart ≫ (G.map (bq ≫ singleChart) ≫ finalMap) :=
      congrArg (fun w : G.obj (I.homology q) ⟶ G.obj (S.obj (A.homology q)) =>
        sourceChart ≫ (w ≫ finalMap)) (G.map_comp bq singleChart).symm

/-- The actual left product comparison induces the finite-diagonal row
augmentation, through the canonical homology isomorphisms. -/
theorem groupedCoefficientAugmentation_homologyMap
    (K : ChainComplex C ℕ) (hK : ∀ u, Projective (K.X u))
    (I : HomologicalComplex₂ Cᵒᵖ cZ cN) {A : ChainComplex Cᵒᵖ ℤ}
    (a : I.flip.X 0 ⟶ A) (ha : ∀ q : ℤ, (I.X q).d 1 0 ≫ a.f q = 0) (q : ℤ) :
    homologyMap (groupedCoefficientAugmentation K I a ha) q ≫
      (originalCoefficientHomologyIso K hK A q).hom =
    (groupedCoefficientHomologyIso K hK I q).hom ≫
      groupedFixedRowAugmentation K (coefficientHomologyResolutionAugmentation I a ha q) := by
  let S := ChainComplex.single₀ Cᵒᵖ
  let G := groupedHomTotal K
  let H := oppositeHomColumns K
  letI : G.PreservesHomology := groupedHomTotal_preservesHomology K hK
  letI : H.PreservesHomology := oppositeHomColumns_preservesHomology K hK
  let θ : S ⋙ G ≅ H := groupedHomTotalSingleIso K
  let b : I ⟶ (S.mapHomologicalComplex cZ).obj A := resolutionAxisAugmentation I a ha
  exact homologyMap_comp_augmentation_chart S G H θ A b q

end CategoryTheory.ProjectiveResolution
