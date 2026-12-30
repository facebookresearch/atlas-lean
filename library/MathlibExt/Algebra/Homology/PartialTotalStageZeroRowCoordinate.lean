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

public import MathlibExt.Algebra.Homology.PartialTotalHomologyCoordinates
public import MathlibExt.Algebra.Homology.PartialTotalFirstPage
public import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology
public import MathlibExt.Algebra.Homology.PartialTotalHasSpectralSequence
public import MathlibExt.Algebra.Homology.PartialTotalZero
public import MathlibExt.Algebra.Homology.PartialTotalSuccessor
public import MathlibExt.Algebra.Homology.TotalComplexFirstColumn
import MathlibExt.Algebra.Homology.PartialTotalAdjacentCore

/-!
# Row-zero inclusions and first-page coordinates

Let `B` be a first-quadrant bicomplex in an abelian category. The vertical complex `B.X 0`
includes in `B.partialTotal 0`, and this inclusion is natural in bicomplex maps. Followed by the
map from `B.partialTotal 0` to the full total complex, it is `firstColumnTotalInclusion B`.

In degree `q`, identify the spectral homology of `⊥ ⟶ 0` in cochain degree `-q` with the first
core interval `-1 ⟶ 0`. The first-page coordinate at `(0, q)` then identifies the homology map
of the row-zero inclusion with the inverse signed-row homology coordinate. The source and
stage isomorphisms satisfy the mapping-cone homology compatibility used in this identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

local notation "core" =>
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- Row-zero inclusion into the zeroth partial total.

The vertical chain complex `B.X 0` maps to `B.partialTotal 0`. Its degree-`q` component is the
summand inclusion of `B.X 0 q` in partial-total degree `q`, using `0 + q = q`. -/
noncomputable def partialTotalZeroRowToPartialTotal :
    B.X 0 ⟶ B.partialTotal 0 := by
  let T := B.firstStupidTrunc 0
  let eRow := B.partialTotalLastRowIso 0
  unfold partialTotal
  exact
    { f := fun q =>
        eRow.inv.f q ≫
          T.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q)
      comm' := by
        intro i j hij
        rw [HomologicalComplex₂.total_d, Preadditive.comp_add]
        simp only [Category.assoc]
        rw [T.ι_D₁, T.ι_D₂]
        rw [T.d₁_eq_zero (ComplexShape.down ℕ) 0 i j (by simp)]
        rw [T.d₂_eq (ComplexShape.down ℕ) 0 hij j (by simp)]
        have hε : ComplexShape.ε₂ (ComplexShape.down ℕ)
            (ComplexShape.down ℕ) (ComplexShape.down ℕ) (0, i) = 1 := by
          rfl
        rw [hε, one_smul]
        simp only [comp_zero, zero_add]
        exact HomologicalComplex.Hom.comm_assoc eRow.inv i j _ }


/-- Degree component of the row-zero partial-total inclusion.

In natural degree `q`, `B.partialTotalZeroRowToPartialTotal.f q` is `B.partialTotalComponent 0
(0 : Fin 1) q q (Nat.zero_add q)`. -/
@[simp]
theorem partialTotalZeroRowToPartialTotal_f (q : ℕ) :
    B.partialTotalZeroRowToPartialTotal.f q =
      B.partialTotalComponent 0 (0 : Fin 1) q q (Nat.zero_add q) := by
  set_option backward.isDefEq.respectTransparency false in
  unfold partialTotalZeroRowToPartialTotal partialTotalComponent
  dsimp only
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (B.partialTotalLastRowIso 0).inv.f q ≫
      (B.firstStupidTrunc 0).ιTotal
        (ComplexShape.down ℕ) 0 q q (Nat.zero_add q) = _
  rfl

/-- Row-zero partial-total inclusion is natural in bicomplex maps.

For a bicomplex morphism `φ : B ⟶ B'`, applying `φ.f 0` before the target row-zero inclusion
equals applying the source row-zero inclusion before the induced map of zeroth partial totals. -/
@[reassoc]
theorem partialTotalZeroRowToPartialTotal_naturality
    {B' : HomologicalComplex₂ C (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)}
    (φ : B ⟶ B') :
    φ.f 0 ≫ B'.partialTotalZeroRowToPartialTotal =
      B.partialTotalZeroRowToPartialTotal ≫ B.partialTotalHom φ 0 := by
  apply HomologicalComplex.hom_ext
  intro q
  simp only [HomologicalComplex.comp_f,
    partialTotalZeroRowToPartialTotal_f]
  exact (B.partialTotalComponent_naturality φ 0 (0 : Fin 1)
    q q (Nat.zero_add q)).symm

/-- First-column total inclusion factors through stage zero.

The row-zero inclusion into `B.partialTotal 0`, followed by `B.partialTotalι 0`, is
`firstColumnTotalInclusion B`. -/
@[reassoc]
theorem partialTotalZeroRowToPartialTotal_comp_partialTotalι :
    B.partialTotalZeroRowToPartialTotal ≫ B.partialTotalι 0 =
      firstColumnTotalInclusion B := by
  apply HomologicalComplex.hom_ext
  intro q
  simp only [HomologicalComplex.comp_f,
    partialTotalZeroRowToPartialTotal_f,
    firstColumnTotalInclusion_f]
  simpa using B.partialTotalComponent_comp_partialTotalι
    0 (0 : Fin 1) q q (Nat.zero_add q)

/-- Compatible source and stage coordinates at filtration zero.

For natural `q`, this data consists of an isomorphism from `H^(-q)(⊥ ⟶ 0)` to the bottom-to-
core spectral homology at `(0, q)`, and an isomorphism from the core filtration-stage homology
to the extended zeroth partial-total homology. It includes their compatibility with the zero-
source mapping-cone homology isomorphism. The stage coordinate is the homology map of the
stage-zero filtration isomorphism, and the source coordinate is equality transport. -/
noncomputable def partialTotalStageZeroSourceCoordinate (q : ℕ) :
    Σ eSource :
        ((B.partialTotalSpectralObject.H (-(q : ℤ))).obj
          (mk₁ (homOfLE
            (show (⊥ : EInt) ≤ ((0 : ℤ) : EInt) by simp)))) ≅
        ((B.partialTotalSpectralObject.H ((core).deg (0, q))).obj
          (mk₁ (homOfLE
            (show (⊥ : EInt) ≤ (core).i₂ (0, q) by simp)))),
      { eStage :
          (B.partialTotalCochainFiltration.obj
              ((core).i₂ (0, q))).homology ((core).deg (0, q)) ≅
            ((B.partialTotal 0).extend
              ComplexShape.embeddingDownNat).homology ((core).deg (0, q)) //
        (B.partialTotalSpectralStepHomologyIso q 0).inv ≫
            eSource.hom ≫
            (B.partialTotalSpectralObjectHObjIso
              ((core).deg (0, q))
              (show (⊥ : EInt) ≤ (core).i₂ (0, q) by simp)).hom =
          ((B.partialTotal 0).extendHomologyIso
            ComplexShape.embeddingDownNat (by
              rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_deg]
              change -(q : ℤ) = -(0 : ℤ) - (q : ℤ)
              omega)).inv ≫
          eStage.inv ≫
          (CochainComplex.mappingConeZeroSourceHomologyIso
            (B.partialTotalCochainFiltration.map
              (homOfLE
                (show (⊥ : EInt) ≤ (core).i₂ (0, q) by simp)))
            B.isZero_partialTotalCochainFiltration_obj_bot
            ((core).deg (0, q))).inv ∧
        HEq eStage
          (HomologicalComplex.homologyMapIso
            (B.partialTotalCochainFiltrationStageIso 0)
            ((core).deg (0, q))) ∧
        eSource.hom = eqToHom (by
          simp only [
            CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_deg]
          rw [show -(q : ℤ) = -(0 : ℤ) - (q : ℤ) by omega]
          simp only [Int.cast_ofNat_Int, Int.neg_zero]
          congr 1) } := by
  let coordinateOf (d : ℤ) (z : EInt)
      (hd : -(q : ℤ) = d)
      (hz : ((0 : ℤ) : EInt) = z) :
      Σ eSource :
          ((B.partialTotalSpectralObject.H (-(q : ℤ))).obj
            (mk₁ (homOfLE
              (show (⊥ : EInt) ≤ ((0 : ℤ) : EInt) by simp)))) ≅
          ((B.partialTotalSpectralObject.H d).obj
            (mk₁ (homOfLE (show (⊥ : EInt) ≤ z by simp)))),
        { eStage :
            (B.partialTotalCochainFiltration.obj z).homology d ≅
              ((B.partialTotal 0).extend
                ComplexShape.embeddingDownNat).homology d //
          (B.partialTotalSpectralStepHomologyIso q 0).inv ≫
              eSource.hom ≫
              (B.partialTotalSpectralObjectHObjIso d
                (show (⊥ : EInt) ≤ z by simp)).hom =
            ((B.partialTotal 0).extendHomologyIso
              ComplexShape.embeddingDownNat hd).inv ≫
            eStage.inv ≫
            (CochainComplex.mappingConeZeroSourceHomologyIso
              (B.partialTotalCochainFiltration.map
                (homOfLE (show (⊥ : EInt) ≤ z by simp)))
              B.isZero_partialTotalCochainFiltration_obj_bot d).inv ∧
          HEq eStage
            (HomologicalComplex.homologyMapIso
              (B.partialTotalCochainFiltrationStageIso 0) d) ∧
          eSource.hom = eqToHom (by
            subst d
            subst z
            rfl) } := by
    let eExtProvider :
        ((B.partialTotal 0).extend
          ComplexShape.embeddingDownNat).homology
            (ComplexShape.embeddingDownNat.f q) ≅
          (B.partialTotal 0).homology q :=
      (B.partialTotal 0).extendHomologyIso
        ComplexShape.embeddingDownNat rfl
    let eExtCoordinate :
        ((B.partialTotal 0).extend
          ComplexShape.embeddingDownNat).homology d ≅
          (B.partialTotal 0).homology q :=
      (B.partialTotal 0).extendHomologyIso
        ComplexShape.embeddingDownNat hd
    subst d
    subst z
    have hExt : eExtProvider = eExtCoordinate := by
      dsimp only [eExtProvider, eExtCoordinate]
      congr 1
    refine ⟨Iso.refl _, ?_⟩
    refine ⟨HomologicalComplex.homologyMapIso
      (B.partialTotalCochainFiltrationStageIso 0) (-(q : ℤ)),
      ?_, HEq.rfl, by rfl⟩
    let hProvider : (⊥ : EInt) ≤ ((0 : ℤ) : EInt) := by simp
    let hCoordinate : (⊥ : EInt) ≤ ((0 : ℤ) : EInt) := by simp
    let eProvider :=
      B.partialTotalSpectralObjectHObjIso
        (-(q : ℤ)) hProvider
    let eCoordinate :=
      B.partialTotalSpectralObjectHObjIso
        (-(q : ℤ)) hCoordinate
    have hHObj : eProvider = eCoordinate := by
      dsimp only [eProvider, eCoordinate]
    let eZeroProvider :=
      CochainComplex.mappingConeZeroSourceHomologyIso
        (B.partialTotalCochainFiltrationBottomStageMap 0)
        B.isZero_partialTotalCochainFiltration_obj_bot
        (-(q : ℤ))
    let eZeroCoordinate :=
      CochainComplex.mappingConeZeroSourceHomologyIso
        (B.partialTotalCochainFiltration.map
          (homOfLE hCoordinate))
        B.isZero_partialTotalCochainFiltration_obj_bot
        (-(q : ℤ))
    have hZero : eZeroProvider = eZeroCoordinate := by
      dsimp only [eZeroProvider, eZeroCoordinate,
        partialTotalCochainFiltrationBottomStageMap]
    rw [B.partialTotalSpectralStepHomologyIso_inv q 0]
    change
      ((eExtProvider.inv ≫
        (HomologicalComplex.homologyMapIso
          (B.partialTotalCochainFiltrationStageIso 0)
          (-(q : ℤ))).inv ≫
        eZeroProvider.inv ≫
        eProvider.inv) ≫
          (Iso.refl _).hom ≫ eCoordinate.hom =
        eExtCoordinate.inv ≫
        (HomologicalComplex.homologyMapIso
          (B.partialTotalCochainFiltrationStageIso 0)
          (-(q : ℤ))).inv ≫
        eZeroCoordinate.inv)
    rw [hExt]
    rw [hZero]
    rw [hHObj]
    simp only [Iso.refl_hom, Category.id_comp]
    have hAssoc :
        ((eExtCoordinate.inv ≫
          (HomologicalComplex.homologyMapIso
            (B.partialTotalCochainFiltrationStageIso 0)
            (-(q : ℤ))).inv ≫
          eZeroCoordinate.inv ≫
          eCoordinate.inv) ≫ eCoordinate.hom) =
        eExtCoordinate.inv ≫
        (HomologicalComplex.homologyMapIso
          (B.partialTotalCochainFiltrationStageIso 0)
          (-(q : ℤ))).inv ≫
        eZeroCoordinate.inv ≫
        (eCoordinate.inv ≫ eCoordinate.hom) := by
      simp only [Category.assoc]
    calc
      ((eExtCoordinate.inv ≫
        (HomologicalComplex.homologyMapIso
          (B.partialTotalCochainFiltrationStageIso 0)
          (-(q : ℤ))).inv ≫
        eZeroCoordinate.inv ≫
        eCoordinate.inv) ≫ eCoordinate.hom) =
          eExtCoordinate.inv ≫
          (HomologicalComplex.homologyMapIso
            (B.partialTotalCochainFiltrationStageIso 0)
            (-(q : ℤ))).inv ≫
          eZeroCoordinate.inv ≫
          (eCoordinate.inv ≫ eCoordinate.hom) := hAssoc
      _ = eExtCoordinate.inv ≫
          (HomologicalComplex.homologyMapIso
            (B.partialTotalCochainFiltrationStageIso 0)
            (-(q : ℤ))).inv ≫
          eZeroCoordinate.inv := by
        simp only [eCoordinate.inv_hom_id, Category.comp_id]
  exact coordinateOf ((core).deg (0, q)) ((core).i₂ (0, q))
    (by
      rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_deg]
      change -(q : ℤ) = -(0 : ℤ) - (q : ℤ)
      omega)
    (by
      rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₂]
      rfl)

/-- Stage-zero homology coordinate is induced by the filtration-stage isomorphism.

The stage isomorphism in `B.partialTotalStageZeroSourceCoordinate q` is heterogeneously equal
to the homology isomorphism induced by `B.partialTotalCochainFiltrationStageIso 0` in the core
degree of `(0, q)`. -/
theorem partialTotalStageZeroSourceCoordinate_stageIso_heq (q : ℕ) :
    HEq (B.partialTotalStageZeroSourceCoordinate q).2.1
      (HomologicalComplex.homologyMapIso
        (B.partialTotalCochainFiltrationStageIso 0)
        ((core).deg (0, q))) :=
  (B.partialTotalStageZeroSourceCoordinate q).2.2.2.1

/-- Bottom-to-zero spectral homology in increasing-core coordinates.

The spectral homology object of `⊥ ⟶ 0` in degree `-q` is isomorphic to the object of `⊥ ⟶
core.i₂ (0, q)` in degree `core.deg (0, q)`. The core has `i₂ (0, q) = 0` and degree `-q`. -/
noncomputable def partialTotalStageZeroSourceIso (q : ℕ) :
    ((B.partialTotalSpectralObject.H (-(q : ℤ))).obj
      (mk₁ (homOfLE
        (show (⊥ : EInt) ≤ ((0 : ℤ) : EInt) by simp)))) ≅
    ((B.partialTotalSpectralObject.H ((core).deg (0, q))).obj
      (mk₁ (homOfLE
        (show (⊥ : EInt) ≤ (core).i₂ (0, q) by simp)))) :=
  (B.partialTotalStageZeroSourceCoordinate q).1

/-- Stage-zero spectral source map is equality transport.

The forward map of `B.partialTotalStageZeroSourceIso q` equals the canonical equality morphism
obtained from `core.deg (0, q) = -q` and `core.i₂ (0, q) = 0`. -/
theorem partialTotalStageZeroSourceIso_hom_eqToHom (q : ℕ) :
    (B.partialTotalStageZeroSourceIso q).hom = eqToHom (by
      simp only [
        CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_deg]
      rw [show -(q : ℤ) = -(0 : ℤ) - (q : ℤ) by omega]
      simp only [Int.cast_ofNat_Int, Int.neg_zero]
      congr 1) := by
  simpa only [partialTotalStageZeroSourceIso] using
    (B.partialTotalStageZeroSourceCoordinate q).2.2.2.2

/-- Stage-zero source transport respects mapping-cone homology coordinates.

Compose the inverse bottom-step homology coordinate with the stage-zero source transport and
the core spectral-object coordinate. The result equals the inverse extension-homology
coordinate, followed by the inverse stage coordinate and the inverse homology isomorphism for
the zero-source mapping cone. -/
theorem partialTotalStageZeroSourceIso_homology_compatibility (q : ℕ) :
    (B.partialTotalSpectralStepHomologyIso q 0).inv ≫
        (B.partialTotalStageZeroSourceIso q).hom ≫
        (B.partialTotalSpectralObjectHObjIso
          ((core).deg (0, q))
          (show (⊥ : EInt) ≤ (core).i₂ (0, q) by simp)).hom =
      ((B.partialTotal 0).extendHomologyIso
        ComplexShape.embeddingDownNat (by
          rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_deg]
          change -(q : ℤ) = -(0 : ℤ) - (q : ℤ)
          omega)).inv ≫
      (B.partialTotalStageZeroSourceCoordinate q).2.1.inv ≫
      (CochainComplex.mappingConeZeroSourceHomologyIso
        (B.partialTotalCochainFiltration.map
          (homOfLE (show (⊥ : EInt) ≤ (core).i₂ (0, q) by simp)))
        B.isZero_partialTotalCochainFiltration_obj_bot
        ((core).deg (0, q))).inv := by
  simpa only [partialTotalStageZeroSourceIso] using
    (B.partialTotalStageZeroSourceCoordinate q).2.2.1

/-- Bottom-to-zero homology as the first core interval.

For natural `q`, the spectral homology of `⊥ ⟶ 0` in degree `-q` is isomorphic to the homology
of the first core interval `core.i₁ (0, q) ⟶ core.i₂ (0, q)`, namely `-1 ⟶ 0`. The lower
filtration stages are zero. -/
noncomputable def partialTotalSpectralStepZeroCoreIso (q : ℕ) :
    ((B.partialTotalSpectralObject.H (-(q : ℤ))).obj
      (mk₁ (homOfLE
        (show (⊥ : EInt) ≤ ((0 : ℤ) : EInt) by simp)))) ≅
    ((B.partialTotalSpectralObject.H ((core).deg (0, q))).obj
      (mk₁ (homOfLE ((core).le₁₂ (0, q))))) := by
  let Y := B.partialTotalSpectralObject
  let pq : ℕ × ℕ := (0, q)
  let d : ℤ := (core).deg pq
  let b : EInt := ⊥
  let m : EInt := (core).i₁ pq
  let z : EInt := (core).i₂ pq
  let hbm : b ≤ m := bot_le
  let hmz : m ≤ z := (core).le₁₂ pq
  let f₁ : b ⟶ m := homOfLE hbm
  let f₂ : m ⟶ z := homOfLE hmz
  let f₁₂ : b ⟶ z := homOfLE (hbm.trans hmz)
  let αCan : mk₁ f₁₂ ⟶ mk₁ f₂ :=
    twoδ₁Toδ₀' b m z hbm hmz
  have hm : m = (((-1 : ℤ) : EInt)) := by
    dsimp only [m, pq]
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₁]
    congr 1
  have hZeroAt (k : ℤ) (x : EInt)
      (hx : x = (((-1 : ℤ) : EInt))) (hbx : (⊥ : EInt) ≤ x) :
      IsZero ((Y.H k).obj (mk₁ (homOfLE hbx))) := by
    subst x
    exact B.isZero_partialTotalSpectralObjectHObj_bot_to_neg
      k (-1) (by omega)
  have hZero₀ : IsZero ((Y.H d).obj (mk₁ f₁)) :=
    hZeroAt d m hm hbm
  have hZero₁ : IsZero ((Y.H (d + 1)).obj (mk₁ f₁)) :=
    hZeroAt (d + 1) m hm hbm
  let _ : IsIso ((Y.H d).map αCan) :=
    Y.isIso_H_map_twoδ₁Toδ₀'
      d (d + 1) rfl b m z hbm hmz hZero₀ hZero₁
  exact B.partialTotalStageZeroSourceIso q ≪≫
    asIso ((Y.H d).map αCan)

/-- First-core source isomorphism factors through the bottom interval.

The forward map of `B.partialTotalSpectralStepZeroCoreIso q` is the stage-zero source
transport followed by the spectral homology map from the interval `⊥ ⟶ core.i₂ (0, q)` to
`core.i₁ (0, q) ⟶ core.i₂ (0, q)`. -/
theorem partialTotalSpectralStepZeroCoreIso_hom (q : ℕ) :
    (B.partialTotalSpectralStepZeroCoreIso q).hom =
      (B.partialTotalStageZeroSourceIso q).hom ≫
        (B.partialTotalSpectralObject.H ((core).deg (0, q))).map
          (twoδ₁Toδ₀' (⊥ : EInt)
            ((core).i₁ (0, q)) ((core).i₂ (0, q))
            bot_le ((core).le₁₂ (0, q))) := by
  rfl

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Bottom-to-zero homology maps to the first-page zero column.

Identify the spectral homology object `H^(-q)(⊥ ⟶ 0)` with the first core interval at `(0,
q)`, then apply the inverse first-page core coordinate. The target is the first-page object
given by the canonical first page of `B.partialTotalSpectralObject`. -/
noncomputable def partialTotalSpectralStepZeroToFirstPage (q : ℕ) :
    ((B.partialTotalSpectralObject.H (-(q : ℤ))).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ((0 : ℤ) : EInt) by simp)))) ⟶
      ((B.partialTotalSpectralObject.spectralSequence core).page (1 : ℤ)).X (0, q) :=
  (B.partialTotalSpectralStepZeroCoreIso q).hom ≫
    (B.partialTotalSpectralObject.spectralSequenceFirstPageXIso core (0, q)
      ((core).i₁ (0, q)) ((core).i₂ (0, q)) rfl rfl
      ((core).deg (0, q)) rfl).inv

private theorem partialTotalZeroRowToPartialTotal_homologyMap_comp_rowQuotient_A5At
    (q : ℕ) :
    HomologicalComplex.homologyMap
          B.partialTotalZeroRowToPartialTotal q ≫
        HomologicalComplex.homologyMap
          (B.partialTotalRowQuotient 0) q =
      (B.totalRowHomologyIsoAt 0 q q (Nat.zero_add q)).inv := by
  have hRow : B.partialTotalZeroRowToPartialTotal ≫ B.partialTotalRowQuotient 0 =
      B.totalRowZeroIso.inv := by
    apply HomologicalComplex.hom_ext
    intro n
    rw [HomologicalComplex.comp_f, B.partialTotalZeroRowToPartialTotal_f,
      B.totalRowZeroIso_inv_f]
    simpa using B.partialTotalComponent_comp_partialTotalRowQuotient 0 n n (Nat.zero_add n)
  rw [← HomologicalComplex.homologyMap_comp, hRow]
  let e := ComplexShape.embeddingDown'Add 1 0
  have hq : e.f q = q := rfl
  have hCycles : HomologicalComplex.cyclesMap B.totalRowZeroIso.inv q =
      HomologicalComplex.cyclesMap (B.signedRowIso 0).inv q ≫
        ((B.signedRow 0).extendCyclesIso e hq).inv := by
    apply (cancel_mono ((B.totalRow 0).iCycles q)).1
    rw [HomologicalComplex.cyclesMap_i, B.totalRowZeroIso_inv_f]
    erw [Category.assoc, HomologicalComplex.extendCyclesIso_inv_iCycles,
      HomologicalComplex.cyclesMap_i_assoc, B.signedRowIso_inv_f]
    simp only [ComplexShape.ε_zero, one_pow, inv_one, one_smul]
    erw [Category.id_comp]
    rfl
  apply (cancel_epi ((B.X 0).homologyπ q)).1
  rw [HomologicalComplex.homologyπ_naturality, hCycles]
  change _ = (B.X 0).homologyπ q ≫ HomologicalComplex.homologyMap (B.signedRowIso 0).inv q ≫
    ((B.signedRow 0).extendHomologyIso e hq).inv
  erw [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_inv]
  rfl

private theorem partialTotalFirstPageRowIsoAt_inv_core_prefix
    (q : ℕ) :
    (B.partialTotalSpectralSequenceFirstPageRowIsoAt 0 q q (Nat.zero_add q)).inv =
      (B.partialTotalStepE₁HomologyIsoAt
        0 q q (Nat.zero_add q)).inv ≫
      (B.partialTotalSpectralObjectHStepIso 0 q).inv ≫
      (B.partialTotalSpectralObject.spectralSequenceFirstPageXIso core (0, q)
        ((core).i₁ (0, q)) ((core).i₂ (0, q)) rfl rfl
        ((core).deg (0, q)) rfl).inv := by
  dsimp only [partialTotalSpectralSequenceFirstPageRowIsoAt, Iso.trans_inv]
  simp only [Category.assoc]

/-- For a commutative square between arrows of integer-indexed cochain complexes in an
abelian category, the induced cone map takes the source cone's right inclusion to the
map on targets followed by the target cone's right inclusion. -/
private theorem inr_composableArrowsFunctor_map
    {X Y : ComposableArrows (CochainComplex C ℤ) 1} (φ : X ⟶ Y) :
    CochainComplex.mappingCone.inr (X.map' 0 1) ≫
        (HomotopyCategory.composableArrowsFunctor C).map φ =
      φ.app 1 ≫ CochainComplex.mappingCone.inr (Y.map' 0 1) :=
  (CochainComplex.mappingCone.triangleMap _ _ _ _ (naturality' φ 0 1)).comm₂

private theorem partialTotalSpectralStepZeroToFirstPage_B11At
    (q : ℕ) :
    (B.partialTotalSpectralStepHomologyIso q 0).inv ≫
        B.partialTotalSpectralStepZeroToFirstPage q =
      HomologicalComplex.homologyMap
          (B.partialTotalRowQuotient 0) q ≫
        (B.partialTotalSpectralSequenceFirstPageRowIsoAt 0 q q (Nat.zero_add q)).inv := by
  let F := B.partialTotalCochainFiltration
  let S := B.partialTotalStepCochainShortComplex 0
  let eStep := B.partialTotalE₁CochainStepIso 0 q
  let z := (core).i₂ (0, q)
  let n₁ := (core).deg (0, q)
  have hmz := (core).le₁₂ (0, q)
  have hbz : (⊥ : EInt) ≤ z := bot_le
  let α := twoδ₁Toδ₀' (⊥ : EInt) ((core).i₁ (0, q)) z bot_le hmz
  let u₀ := F.map (homOfLE hbz)
  let u₁ := F.map (homOfLE hmz)
  let t := (F.mapComposableArrows 1).map α
  let coneAlpha : CochainComplex.mappingCone u₀ ⟶ CochainComplex.mappingCone u₁ :=
    (HomotopyCategory.composableArrowsFunctor C).map t
  let coneStep : CochainComplex.mappingCone u₁ ⟶ CochainComplex.mappingCone S.f :=
    (HomotopyCategory.composableArrowsFunctor C).map eStep.hom
  have hInrAlpha : CochainComplex.mappingCone.inr u₀ ≫ coneAlpha =
      CochainComplex.mappingCone.inr u₁ := by
    have h : CochainComplex.mappingCone.inr u₀ ≫ coneAlpha =
        F.map (𝟙 z) ≫ CochainComplex.mappingCone.inr u₁ :=
      inr_composableArrowsFunctor_map t
    rw [h, F.map_id, Category.id_comp]
  have hInrStep : CochainComplex.mappingCone.inr u₁ ≫ coneStep =
      (B.partialTotalCochainFiltrationStageIso 0).hom ≫ CochainComplex.mappingCone.inr S.f := by
    have hRight : (eStep.app 1).hom = (B.partialTotalCochainFiltrationStageIso 0).hom := by
      dsimp only [eStep]
      rw [B.partialTotalE₁CochainStepIso_app_one,
        eq_of_heq (B.partialTotalE₁StepIso_app_one_heq 0 q)]
      rfl
    erw [← hRight]
    exact inr_composableArrowsFunctor_map eStep.hom
  let stageInv : S.X₂ ⟶ F.obj z := (B.partialTotalCochainFiltrationStageIso 0).inv
  have hChain :
      stageInv ≫
          CochainComplex.mappingCone.inr u₀ ≫
          coneAlpha ≫ coneStep ≫
          CochainComplex.mappingCone.descShortComplex S ≫
          (B.partialTotalStepCochainX₃Iso 0).hom =
        HomologicalComplex.extendMap
          (B.partialTotalRowQuotient 0)
            ComplexShape.embeddingDownNat := by
    rw [reassoc_of% hInrAlpha, reassoc_of% hInrStep]
    dsimp only [stageInv]
    erw [Category.assoc, Iso.inv_hom_id_assoc,
      CochainComplex.mappingCone.inr_descShortComplex_assoc]
    exact eq_of_heq (B.partialTotalStepCochain_g_comp_X₃Iso_hom_heq 0)
  have hChainHom := congrArg (fun f => HomologicalComplex.homologyMap f n₁) hChain
  simp only [HomologicalComplex.homologyMap_comp] at hChainHom
  let eZero :=
    CochainComplex.mappingConeZeroSourceHomologyIso
      u₀ B.isZero_partialTotalCochainFiltration_obj_bot n₁
  have hZeroInv :
      eZero.inv =
        HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.inr u₀) n₁ := by
    apply (cancel_mono eZero.hom).1
    rw [eZero.inv_hom_id]
    exact
      (CochainComplex.homologyMap_inr_comp_mappingConeZeroSourceHomologyIso_hom
        u₀ B.isZero_partialTotalCochainFiltration_obj_bot n₁).symm
  have hdeg : ComplexShape.embeddingDownNat.f q = n₁ := by
    dsimp only [n₁]
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_deg]
    change -((q : ℕ) : ℤ) = -(0 : ℤ) - (q : ℤ)
    omega
  have hExt :=
    HomologicalComplex.extendHomologyIso_hom_naturality
      (φ := B.partialTotalRowQuotient 0)
      (e := ComplexShape.embeddingDownNat)
      (j := q) (j' := n₁) (hj' := hdeg)
  let eStage := (B.partialTotalStageZeroSourceCoordinate q).2.1
  let eExt :=
    (B.partialTotal 0).extendHomologyIso
      ComplexShape.embeddingDownNat hdeg
  let eTargetH := B.partialTotalSpectralObjectHObjIso n₁ hmz
  have hStageInv : eStage.inv = HomologicalComplex.homologyMap
      (B.partialTotalCochainFiltrationStageIso 0).inv n₁ := by
    dsimp only [eStage]
    rw [eq_of_heq (B.partialTotalStageZeroSourceCoordinate_stageIso_heq q)]
    exact HomologicalComplex.homologyMapIso_inv _ _
  -- Use the forward core map directly, without reconstructing its inverse.
  have hSourceCone :
      (B.partialTotalSpectralStepHomologyIso q 0).inv ≫
          (B.partialTotalSpectralStepZeroCoreIso q).hom ≫
          eTargetH.hom =
        eExt.inv ≫ eStage.inv ≫ eZero.inv ≫
          HomologicalComplex.homologyMap coneAlpha n₁ := by
    have hH := B.partialTotalSpectralObjectHObjIso_hom_naturality n₁ hbz hmz α
    rw [B.partialTotalSpectralStepZeroCoreIso_hom, Category.assoc, hH]
    exact (reassoc_of% (B.partialTotalStageZeroSourceIso_homology_compatibility q))
      (HomologicalComplex.homologyMap coneAlpha n₁)
  have hHStep : (B.partialTotalSpectralObjectHStepIso 0 q).hom =
      eTargetH.hom ≫ HomologicalComplex.homologyMap coneStep n₁ := rfl
  have hRow :
      (B.partialTotalStepE₁HomologyIsoAt
        0 q q (Nat.zero_add q)).hom =
        HomologicalComplex.homologyMap
            (CochainComplex.mappingCone.descShortComplex S) n₁ ≫
          HomologicalComplex.homologyMap
            (B.partialTotalStepCochainX₃Iso 0).hom n₁ ≫
          ((B.totalRow 0).extendHomologyIso
            ComplexShape.embeddingDownNat hdeg).hom := by
    dsimp only [partialTotalStepE₁HomologyIsoAt, S, n₁]
    simp only [Iso.trans_hom,
      HomologicalComplex.homologyMapIso_hom, asIso_hom]
  have hPost :
      (B.partialTotalSpectralStepHomologyIso q 0).inv ≫
          (B.partialTotalSpectralStepZeroCoreIso q).hom ≫
          (B.partialTotalSpectralObjectHStepIso 0 q).hom ≫
          (B.partialTotalStepE₁HomologyIsoAt
            0 q q (Nat.zero_add q)).hom =
        HomologicalComplex.homologyMap
          (B.partialTotalRowQuotient 0) q := by
    rw [hHStep, hRow]
    erw [Category.assoc eTargetH.hom, reassoc_of% hSourceCone, hStageInv, hZeroInv,
      reassoc_of% hChainHom, hExt]
    exact Iso.inv_hom_id_assoc _ _
  have hPrefix :=
    B.partialTotalFirstPageRowIsoAt_inv_core_prefix q
  rw [hPrefix]
  unfold partialTotalSpectralStepZeroToFirstPage
  rw [← hPost]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]


/-- Row-zero homology inclusion agrees with the first-page row coordinate.

The homology map of `B.X 0 ⟶ B.partialTotal 0`, followed by the inverse spectral-step homology
coordinate and the map to the first-page object at `(0, q)`, equals the inverse total-row
homology coordinate followed by the inverse first-page row coordinate. Both sides have source
`H_q(B.X 0)`. -/
theorem
    partialTotalZeroRowToPartialTotal_homologyMap_comp_stepZeroToFirstPage
    (q : ℕ) :
    HomologicalComplex.homologyMap
          B.partialTotalZeroRowToPartialTotal q ≫
        (B.partialTotalSpectralStepHomologyIso q 0).inv ≫
        B.partialTotalSpectralStepZeroToFirstPage q =
      (B.totalRowHomologyIsoAt 0 q q (Nat.zero_add q)).inv ≫
          (B.partialTotalSpectralSequenceFirstPageRowIsoAt
          0 q q (Nat.zero_add q)).inv := by
  rw [B.partialTotalSpectralStepZeroToFirstPage_B11At q]
  simp only [← Category.assoc]
  rw [B.partialTotalZeroRowToPartialTotal_homologyMap_comp_rowQuotient_A5At q]
end HomologicalComplex₂

end
