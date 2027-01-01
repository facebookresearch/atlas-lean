/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalSecondPageOfShapes
public import MathlibExt.Algebra.Homology.PartialTotalHomologyCoordinates
public import MathlibExt.Algebra.Homology.FirstQuadrantSpectralSequenceSupport
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.ImageQuotient

/-!
# Finite convergence in the canonical partial-total coordinates

The native zero-source mapping-cone comparison identifies every bottom
interval with the homology of its actual completed filtration stage. These
comparisons preserve the original stage maps. They are the coordinates used
to compare the canonical spectral quotient with the existing homology
filtration and its actual cokernel graded pieces.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

set_option backward.isDefEq.respectTransparency false in
private theorem bottomInterval_homology_naturality
    (k : ℤ) {s t : EInt} (hs : ⊥ ≤ s) (ht : ⊥ ≤ t) (hst : s ≤ t) :
    (B.partialTotalSpectralObject.H k).map
        (homMk₁ (𝟙 _) (homOfLE hst) (by subsingleton) :
          mk₁ (homOfLE hs) ⟶ mk₁ (homOfLE ht)) ≫
      (B.partialTotalSpectralObjectHObjIso k ht).hom ≫
      (CochainComplex.mappingConeZeroSourceHomologyIso
        (B.partialTotalCochainFiltration.map (homOfLE ht))
        B.isZero_partialTotalCochainFiltration_obj_bot k).hom =
    (B.partialTotalSpectralObjectHObjIso k hs).hom ≫
      (CochainComplex.mappingConeZeroSourceHomologyIso
        (B.partialTotalCochainFiltration.map (homOfLE hs))
        B.isZero_partialTotalCochainFiltration_obj_bot k).hom ≫
      HomologicalComplex.homologyMap
        (B.partialTotalCochainFiltration.map (homOfLE hst)) k := by
  let F := B.partialTotalCochainFiltration
  let α : mk₁ (homOfLE hs) ⟶ mk₁ (homOfLE ht) :=
    homMk₁ (𝟙 _) (homOfLE hst) (by subsingleton)
  let f := F.map (homOfLE hs)
  let f' := F.map (homOfLE ht)
  let stageMap := F.map (homOfLE hst)
  have hcomm : f ≫ stageMap = 𝟙 _ ≫ f' := by
    dsimp only [f, f', stageMap]
    rw [Category.id_comp, ← F.map_comp]
    apply F.congr_map
    subsingleton
  have hConeMap :
      (HomotopyCategory.composableArrowsFunctor C).map
          ((F.mapComposableArrows 1).map α) =
        CochainComplex.mappingCone.map f f' (𝟙 _) stageMap hcomm := by
    dsimp only [HomotopyCategory.composableArrowsFunctor]
    congr 2
    · change F.map (𝟙 _) = 𝟙 _
      exact F.map_id _
  have hH := B.partialTotalSpectralObjectHObjIso_hom_naturality k hs ht α
  have hCone := CochainComplex.mappingConeZeroSourceHomologyIso_hom_naturality
    f f' B.isZero_partialTotalCochainFiltration_obj_bot
    B.isZero_partialTotalCochainFiltration_obj_bot (𝟙 _) stageMap hcomm k
  have hConeRaw :
      HomologicalComplex.homologyMap
        ((HomotopyCategory.composableArrowsFunctor C).map
          ((F.mapComposableArrows 1).map α)) k ≫
        (CochainComplex.mappingConeZeroSourceHomologyIso
          f' B.isZero_partialTotalCochainFiltration_obj_bot k).hom =
      (CochainComplex.mappingConeZeroSourceHomologyIso
        f B.isZero_partialTotalCochainFiltration_obj_bot k).hom ≫
        HomologicalComplex.homologyMap stageMap k := by
    simpa only [hConeMap] using hCone
  rw [reassoc_of% hH, hConeRaw]

/-- For every completed stage, including negative and infinite indices, the
bottom-interval spectral homology is the homology of the actual stage complex.
The isomorphism uses the native zero-source cone and extension comparisons. -/
noncomputable def partialTotalSpectralStageHomologyIso (n : ℕ) (i : EInt) :
    ((B.partialTotalSpectralObject.H (-(n : ℤ))).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)))) ≅
      (B.partialTotalEIntFiltration.obj i).homology n :=
  B.partialTotalSpectralObjectHObjIso (-(n : ℤ)) bot_le ≪≫
    CochainComplex.mappingConeZeroSourceHomologyIso
      (B.partialTotalCochainFiltration.map (homOfLE (show (⊥ : EInt) ≤ i from bot_le)))
      B.isZero_partialTotalCochainFiltration_obj_bot (-(n : ℤ)) ≪≫
    (B.partialTotalEIntFiltration.obj i).extendHomologyIso ComplexShape.embeddingDownNat rfl

/-- The actual stage comparisons preserve every completed-filtration map. -/
@[reassoc]
theorem partialTotalSpectralStageHomologyIso_hom_naturality
    (n : ℕ) {i j : EInt} (h : i ≤ j) :
    (B.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE h) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le))) ≫
      (B.partialTotalSpectralStageHomologyIso n j).hom =
    (B.partialTotalSpectralStageHomologyIso n i).hom ≫
      HomologicalComplex.homologyMap (B.partialTotalEIntFiltration.map (homOfLE h)) n := by
  let k : ℤ := -(n : ℤ)
  let e := ComplexShape.embeddingDownNat
  let F := B.partialTotalEIntFiltration
  let G := B.partialTotalCochainFiltration
  let H := B.partialTotalSpectralObject.H k
  let α : mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
      mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le)) :=
    homMk₁ (𝟙 _) (homOfLE h) (by subsingleton)
  let f : F.obj i ⟶ F.obj j := F.map (homOfLE h)
  let g : G.obj i ⟶ G.obj j := G.map (homOfLE h)
  let A (s : EInt) := B.partialTotalSpectralObjectHObjIso k
    (show (⊥ : EInt) ≤ s from bot_le)
  let Z (s : EInt) := CochainComplex.mappingConeZeroSourceHomologyIso
    (G.map (homOfLE (show (⊥ : EInt) ≤ s from bot_le)))
    B.isZero_partialTotalCochainFiltration_obj_bot k
  let D (s : EInt) : (G.obj s).homology k ≅ (F.obj s).homology n :=
    (F.obj s).extendHomologyIso e (rfl : e.f n = k)
  have hH : H.map α ≫ (A j).hom ≫ (Z j).hom =
      (A i).hom ≫ (Z i).hom ≫ HomologicalComplex.homologyMap g k :=
    bottomInterval_homology_naturality B k bot_le bot_le h
  have hExtend : HomologicalComplex.homologyMap g k ≫ (D j).hom =
      (D i).hom ≫ HomologicalComplex.homologyMap f n :=
    HomologicalComplex.extendHomologyIso_hom_naturality
      (φ := f) (e := e) (j := n) (j' := k) rfl
  change H.map α ≫ (A j).hom ≫ (Z j).hom ≫ (D j).hom =
    ((A i).hom ≫ (Z i).hom ≫ (D i).hom) ≫ HomologicalComplex.homologyMap f n
  have h₁ : H.map α ≫ (A j).hom ≫ (Z j).hom ≫ (D j).hom =
      (H.map α ≫ (A j).hom ≫ (Z j).hom) ≫ (D j).hom := by
    simp only [Category.assoc]
  have h₂ : ((A i).hom ≫ (Z i).hom ≫ HomologicalComplex.homologyMap g k) ≫ (D j).hom =
      (A i).hom ≫ (Z i).hom ≫ (HomologicalComplex.homologyMap g k ≫ (D j).hom) := by
    simp only [Category.assoc]
  have h₃ : (A i).hom ≫ (Z i).hom ≫ ((D i).hom ≫ HomologicalComplex.homologyMap f n) =
      ((A i).hom ≫ (Z i).hom ≫ (D i).hom) ≫ HomologicalComplex.homologyMap f n := by
    simp only [Category.assoc]
  exact h₁.trans ((congrArg (fun t => t ≫ (D j).hom) hH).trans
    (h₂.trans ((congrArg (fun t => (A i).hom ≫ (Z i).hom ≫ t) hExtend).trans h₃)))

/-- The top-stage comparison is the existing native comparison to homology
of the same original total complex. -/
@[simp]
theorem partialTotalSpectralStageHomologyIso_top (n : ℕ) :
    B.partialTotalSpectralStageHomologyIso n ⊤ =
      B.partialTotalSpectralAbutmentHomologyIso n := by
  rfl

/-- The original spectral bottom-to-stage map, followed by the existing total
homology coordinate, is the actual stage map to total homology. -/
@[reassoc]
theorem partialTotalSpectralStageToTotal_homologySquare (n : ℕ) (i : EInt) :
    (B.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE (show i ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
      (B.partialTotalSpectralAbutmentHomologyIso n).hom =
    (B.partialTotalSpectralStageHomologyIso n i).hom ≫
      (B.partialTotalHomologyToTotal n).app i := by
  have hmap : (B.partialTotalHomologyToTotal n).app i =
      HomologicalComplex.homologyMap
        (B.partialTotalEIntFiltration.map (homOfLE (show i ≤ (⊤ : EInt) from le_top))) n := by
    change HomologicalComplex.homologyMap
        (B.partialTotalEIntFiltration.map
          (homOfLE (show i ≤ (⊤ : EInt) from le_top)) ≫
            eqToHom B.partialTotalEIntFiltration_obj_top) n = _
    let a : B.partialTotalEIntFiltration.obj i ⟶ B.partialTotalEIntFiltration.obj ⊤ :=
      B.partialTotalEIntFiltration.map (homOfLE (show i ≤ (⊤ : EInt) from le_top))
    have he :
        (eqToHom B.partialTotalEIntFiltration_obj_top :
          B.partialTotalEIntFiltration.obj ⊤ ⟶ B.total (ComplexShape.down ℕ)) =
          𝟙 (B.partialTotalEIntFiltration.obj ⊤) :=
      eqToHom_refl (B.partialTotalEIntFiltration.obj ⊤) _
    exact congrArg (fun f => HomologicalComplex.homologyMap f n)
      ((congrArg (fun f => a ≫ f) he).trans (Category.comp_id a))
  let ht : i ≤ (⊤ : EInt) := le_top
  let f : B.partialTotalEIntFiltration.obj i ⟶ B.total (ComplexShape.down ℕ) :=
    B.partialTotalEIntFiltration.map (homOfLE ht)
  let H := B.partialTotalSpectralObject.H (-(n : ℤ))
  let a := H.map
    (homMk₁ (𝟙 _) (homOfLE ht) (by subsingleton) :
      mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
        mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))
  have hstage :
      a ≫ (B.partialTotalSpectralStageHomologyIso n (⊤ : EInt)).hom =
        (B.partialTotalSpectralStageHomologyIso n i).hom ≫
          HomologicalComplex.homologyMap f n :=
    B.partialTotalSpectralStageHomologyIso_hom_naturality n ht
  have htop :
      (B.partialTotalSpectralStageHomologyIso n (⊤ : EInt)).hom =
        (B.partialTotalSpectralAbutmentHomologyIso n).hom :=
    congrArg Iso.hom (B.partialTotalSpectralStageHomologyIso_top n)
  rw [hmap]
  exact (congrArg (fun t => a ≫ t) htop).symm.trans hstage

/-- The actual spectral stage-to-total arrow is the existing partial-total
homology arrow in the native stage and total coordinates. -/
noncomputable def partialTotalSpectralStageToTotalArrowIso (n : ℕ) (i : EInt) :
    Arrow.mk ((B.partialTotalSpectralObject.H (-(n : ℤ))).map
      (homMk₁ (𝟙 _) (homOfLE (show i ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
        mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
          mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))) ≅
      Arrow.mk ((B.partialTotalHomologyToTotal n).app i) :=
  Arrow.isoMk' _ _ (B.partialTotalSpectralStageHomologyIso n i)
    (B.partialTotalSpectralAbutmentHomologyIso n)
    (B.partialTotalSpectralStageToTotal_homologySquare n i).symm

/-- Images of the original spectral bottom-to-stage arrows are the actual
steps of the existing partial-total homology filtration. -/
noncomputable def partialTotalSpectralStageImageIso (n : ℕ) (i : EInt) :
    image ((B.partialTotalSpectralObject.H (-(n : ℤ))).map
      (homMk₁ (𝟙 _) (homOfLE (show i ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
        mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
          mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))) ≅
      (B.partialTotalHomologyFiltration n).obj i :=
  (Limits.im (C := C)).mapIso (B.partialTotalSpectralStageToTotalArrowIso n i)

private theorem spectralStage_comp_toTotal (n : ℕ) {i j : EInt} (h : i ≤ j) :
    (B.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE h) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le))) ≫
      (B.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE (show j ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) =
    (B.partialTotalSpectralObject.H (-(n : ℤ))).map
      (homMk₁ (𝟙 _) (homOfLE (show i ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
        mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
          mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) := by
  rw [← Functor.map_comp]
  apply Functor.congr_map
  subsingleton

private noncomputable def spectralStageCompositeToTotalArrowIso
    (n : ℕ) {i j : EInt} (h : i ≤ j) :
    Arrow.mk ((B.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE h) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le))) ≫
      (B.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE (show j ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))) ≅
      Arrow.mk ((B.partialTotalHomologyToTotal n).app i) :=
  Arrow.isoMk' _ _ (B.partialTotalSpectralStageHomologyIso n i)
    (B.partialTotalSpectralAbutmentHomologyIso n) (by
      rw [spectralStage_comp_toTotal B n h]
      exact (B.partialTotalSpectralStageToTotal_homologySquare n i).symm)

private theorem spectralStageImageSquare (n : ℕ) {i j : EInt} (h : i ≤ j) :
    CategoryTheory.imageCompMap
        ((B.partialTotalSpectralObject.H (-(n : ℤ))).map
          (homMk₁ (𝟙 _) (homOfLE h) (by subsingleton) :
            mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
              mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le))))
        ((B.partialTotalSpectralObject.H (-(n : ℤ))).map
          (homMk₁ (𝟙 _) (homOfLE (show j ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
            mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le)) ⟶
              mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))) ≫
      (B.partialTotalSpectralStageImageIso n j).hom =
    ((Limits.im (C := C)).mapIso
      (spectralStageCompositeToTotalArrowIso B n h)).hom ≫
        (B.partialTotalHomologyFiltration n).diagram.map (homOfLE h) := by
  let F := B.partialTotalHomologyFiltration n
  let a := (B.partialTotalSpectralObject.H (-(n : ℤ))).map
    (homMk₁ (𝟙 _) (homOfLE h) (by subsingleton) :
      mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
        mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le)))
  let b := (B.partialTotalSpectralObject.H (-(n : ℤ))).map
    (homMk₁ (𝟙 _) (homOfLE (show j ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
      mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le)) ⟶
        mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))
  let e := (Limits.im (C := C)).mapIso (spectralStageCompositeToTotalArrowIso B n h)
  have hcurrent := image.map_ι (B.partialTotalSpectralStageToTotalArrowIso n j).hom
  change (B.partialTotalSpectralStageImageIso n j).hom ≫ F.ι.app j =
    image.ι b ≫ (B.partialTotalSpectralAbutmentHomologyIso n).hom at hcurrent
  have hprevious := image.map_ι (spectralStageCompositeToTotalArrowIso B n h).hom
  change e.hom ≫ F.ι.app i =
    image.ι (a ≫ b) ≫ (B.partialTotalSpectralAbutmentHomologyIso n).hom at hprevious
  let step := F.diagram.map (homOfLE h)
  let c := (B.partialTotalSpectralAbutmentHomologyIso n).hom
  let u := CategoryTheory.imageCompMap a b
  let w := (B.partialTotalSpectralStageImageIso n j).hom
  have hstep : step ≫ F.ι.app j = F.ι.app i :=
    B.partialTotalHomologyFiltration_map_comp_ι n h
  have h₁ : (u ≫ w) ≫ F.ι.app j = u ≫ image.ι b ≫ c :=
    (Category.assoc u w (F.ι.app j)).trans (congrArg (fun t => u ≫ t) hcurrent)
  have h₂ : u ≫ image.ι b ≫ c = image.ι (a ≫ b) ≫ c :=
    (Category.assoc u (image.ι b) c).symm.trans
      (congrArg (fun t => t ≫ c) (CategoryTheory.imageCompMap_ι a b))
  have h₃ : image.ι (a ≫ b) ≫ c = e.hom ≫ F.ι.app i := hprevious.symm
  have h₄ : e.hom ≫ F.ι.app i = (e.hom ≫ step) ≫ F.ι.app j :=
    (congrArg (fun t => e.hom ≫ t) hstep).symm.trans
      (Category.assoc e.hom step (F.ι.app j)).symm
  apply (cancel_mono (F.ι.app j)).1
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- The original spectral nested-image cokernel is the actual cokernel of the
same completed-filtration step on homology. The isomorphism preserves the
native stage and total coordinates. -/
@[no_expose]
noncomputable def partialTotalSpectralImageStepCokernelIso
    (n : ℕ) {i j : EInt} (h : i ≤ j) :
    cokernel (CategoryTheory.imageCompMap
      ((B.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE h) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le))))
      ((B.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE (show j ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))))) ≅
      cokernel ((B.partialTotalHomologyFiltration n).diagram.map (homOfLE h)) :=
  cokernel.mapIso _ _
    ((Limits.im (C := C)).mapIso (spectralStageCompositeToTotalArrowIso B n h))
    (B.partialTotalSpectralStageImageIso n j) (spectralStageImageSquare B n h)

/-- The canonical spectral term with bottom and top endpoints and the two
actual adjacent homology-filtration indices. It is an actual native `E` term. -/
noncomputable def partialTotalCanonicalGradedTerm (n p : ℕ) : C :=
  B.partialTotalSpectralObject.E
    (homOfLE (show (⊥ : EInt) ≤ partialTotalHomologyPreviousIndex p from bot_le))
    (homOfLE (partialTotalHomologyPreviousIndex_le p))
    (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (-(n : ℤ) + 1)

/-- The actual canonical spectral term is the nested-image quotient from its
native six-term exact sequence. The incoming boundary and the stage map are
the original spectral maps. -/
noncomputable def partialTotalCanonicalGradedTermImageQuotientIso (n p : ℕ) :
    B.partialTotalCanonicalGradedTerm n p ≅
      cokernel (CategoryTheory.imageCompMap
        ((B.partialTotalSpectralObject.H (-(n : ℤ))).map
          (homMk₁ (𝟙 _) (homOfLE (partialTotalHomologyPreviousIndex_le p))
            (by subsingleton) :
              mk₁ (homOfLE (show (⊥ : EInt) ≤ partialTotalHomologyPreviousIndex p
                from bot_le)) ⟶
              mk₁ (homOfLE (show (⊥ : EInt) ≤ ((p : ℤ) : EInt) from bot_le))))
        ((B.partialTotalSpectralObject.H (-(n : ℤ))).map
          (homMk₁ (𝟙 _) (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))
            (by subsingleton) :
              mk₁ (homOfLE (show (⊥ : EInt) ≤ ((p : ℤ) : EInt) from bot_le)) ⟶
              mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))))) := by
  let f : (⊥ : EInt) ⟶ partialTotalHomologyPreviousIndex p := homOfLE bot_le
  let g := homOfLE (partialTotalHomologyPreviousIndex_le p)
  let h : ((p : ℤ) : EInt) ⟶ ⊤ := homOfLE le_top
  let fg : (⊥ : EInt) ⟶ ((p : ℤ) : EInt) := homOfLE bot_le
  let μ : (⊥ : EInt) ⟶ ⊤ := homOfLE bot_le
  have hfg : f ≫ g = fg := Subsingleton.elim _ _
  have hμ : fg ≫ h = μ := Subsingleton.elim _ _
  let n₀ : ℤ := -((n + 1 : ℕ) : ℤ)
  let n₁ : ℤ := -(n : ℤ)
  let n₂ : ℤ := -(n : ℤ) + 1
  let a := (B.partialTotalSpectralObject.H n₁).map (twoδ₂Toδ₁ f g fg hfg)
  let δ := B.partialTotalSpectralObject.δ fg h n₀ n₁ (by dsimp [n₀, n₁]; omega)
  let b := (B.partialTotalSpectralObject.H n₁).map (twoδ₂Toδ₁ fg h μ hμ)
  let S : ShortComplex C := B.partialTotalSpectralObject.cokernelSequenceE f g h fg hfg n₀ n₁ n₂
  have hS : S.Exact := B.partialTotalSpectralObject.cokernelSequenceE_exact f g h fg hfg n₀ n₁ n₂
  letI : Epi S.g := by dsimp only [S]; infer_instance
  let canonical : CokernelCofork S.f := CokernelCofork.ofπ S.g S.zero
  let standard : CokernelCofork S.f :=
    CokernelCofork.ofπ (cokernel.π S.f) (cokernel.condition S.f)
  have hCanonical : IsColimit canonical := hS.gIsCokernel
  have hStandard : IsColimit standard := cokernelIsCokernel S.f
  let e : cokernel S.f ≅ S.X₃ :=
    IsColimit.coconePointUniqueUpToIso hStandard hCanonical
  have hzero : δ ≫ b = 0 :=
    B.partialTotalSpectralObject.zero₁ fg h μ hμ n₀ n₁ (by dsimp [n₀, n₁]; omega)
  have hex : (ShortComplex.mk δ b hzero).Exact :=
    B.partialTotalSpectralObject.exact₁ fg h μ hμ n₀ n₁ (by dsimp [n₀, n₁]; omega)
  change S.X₃ ≅ cokernel (CategoryTheory.imageCompMap a b)
  exact e.symm ≪≫ CategoryTheory.imageQuotientBiprodIso a δ b hzero hex

/-- The canonical spectral term is the actual cokernel graded object of the
existing partial-total homology filtration. It is earned from the original
image maps and the native exact spectral sequence. -/
noncomputable def partialTotalCanonicalGradedTermIso (n p : ℕ) :
    B.partialTotalCanonicalGradedTerm n p ≅ B.partialTotalHomologyGradedPiece n p :=
  B.partialTotalCanonicalGradedTermImageQuotientIso n p ≪≫
    B.partialTotalSpectralImageStepCokernelIso n (partialTotalHomologyPreviousIndex_le p)

/-- The native piecewise previous-stage index is the uniform integer index
`p - 1`, including the zero-stage predecessor `-1`. -/
theorem partialTotalHomologyPreviousIndex_eq_sub (p : ℕ) :
    partialTotalHomologyPreviousIndex p = (((p : ℤ) - (1 : ℤ) : ℤ) : EInt) := by
  cases p with
  | zero => rfl
  | succ p =>
    have hp : (p : ℤ) = ((p + 1 : ℕ) : ℤ) - (1 : ℤ) := by omega
    exact congrArg (fun t : ℤ => (t : EInt)) hp

private theorem isZero_cochainStage_of_neg (z : ℤ) (hz : z < 0) :
    IsZero ((horizontalCompleteFiltrationCochainDiagram B).obj (z : EInt)) := by
  have hstage : IsZero (B.partialTotalEIntFiltration.obj (z : EInt)) := by
    change IsZero (CategoryTheory.Functor.nonnegativeIntObj B.partialTotalFunctor z)
    exact CategoryTheory.Functor.isZero_nonnegativeIntObj_of_neg
      B.partialTotalFunctor z hz
  change IsZero ((ComplexShape.embeddingDownNat.extendFunctor C).obj
    (B.partialTotalEIntFiltration.obj (z : EInt)))
  exact (ComplexShape.embeddingDownNat.extendFunctor C).map_isZero hstage

private theorem spectralH_isZero_of_target_neg
    {i : EInt} (z : ℤ) (hz : z < 0) (h : i ≤ (z : EInt)) (k : ℤ) :
    IsZero ((B.partialTotalSpectralObject.H k).obj (mk₁ (homOfLE h))) := by
  have htarget : IsZero
      (((horizontalCompleteFiltrationCochainDiagram B).obj (z : EInt)).X k) :=
    (HomologicalComplex.eval C (ComplexShape.up ℤ) k).map_isZero
      (B.isZero_cochainStage_of_neg z hz)
  exact horizontalCompleteFiltrationSpectralObject_H_isZero_of_epi_f B h k
    (hfEpi := htarget.epi _)

private theorem spectralH_isZero_upper_toTop
    (r : ℤ) (p q : ℕ) (h : (q : ℤ) + 2 ≤ r) :
    IsZero ((B.partialTotalSpectralObject.H (-((p + q + 1 : ℕ) : ℤ))).obj
      (mk₁ (homOfLE (show (((p : ℤ) + r - (1 : ℤ) : ℤ) : EInt) ≤ ⊤ from le_top)))) := by
  let t : ℕ := p + q + 1
  let z : ℤ := (p : ℤ) + r - 1
  have hz : 0 ≤ z := by dsimp [z]; omega
  have ht : t ≤ z.toNat := by dsimp [z, t]; omega
  have hsource : IsIso ((partialTotalEIntFiltrationι B (z : EInt)).f t) :=
    partialTotalEIntFiltrationι_f_isIso_of_nonneg B z hz t ht
  let F := B.partialTotalEIntFiltration
  let top : F.obj ⊤ ≅ B.total (ComplexShape.down ℕ) :=
    eqToIso B.partialTotalEIntFiltration_obj_top
  have htopId : F.map (homOfLE (show (⊤ : EInt) ≤ ⊤ from le_top)) = 𝟙 (F.obj ⊤) :=
    (congrArg F.map (Subsingleton.elim _ (𝟙 (⊤ : EInt)))).trans (F.map_id ⊤)
  have htopEq : partialTotalEIntFiltrationι B ⊤ = top.hom := by
    change F.map (homOfLE (show (⊤ : EInt) ≤ ⊤ from le_top)) ≫ top.hom = top.hom
    exact (congrArg (fun s => s ≫ top.hom) htopId).trans (Category.id_comp _)
  have htop : IsIso (partialTotalEIntFiltrationι B ⊤) :=
    htopEq.symm ▸ inferInstanceAs (IsIso top.hom)
  have hj : IsIso ((partialTotalEIntFiltrationι B ⊤).f t) := by
    let _ := htop
    infer_instance
  let hzTop : (z : EInt) ≤ ⊤ := le_top
  have hmap : IsIso ((F.map (homOfLE hzTop)).f t) :=
    horizontalCompleteFilteredTotalMap_f_isIso_of_toTotal B hzTop t
      (hi := hsource) (hj := hj)
  have hcochain : IsIso (((horizontalCompleteFiltrationCochainDiagram B).map
      (homOfLE hzTop)).f (-(t : ℤ))) :=
    horizontalCompleteFiltrationCochainDiagram_map_f_isIso B hzTop t (hmap := hmap)
  have hepi : Epi (((horizontalCompleteFiltrationCochainDiagram B).map
      (homOfLE hzTop)).f (-(t : ℤ))) := by
    let _ := hcochain
    infer_instance
  change IsZero ((B.partialTotalSpectralObject.H (-(t : ℤ))).obj (mk₁ (homOfLE hzTop)))
  exact horizontalCompleteFiltrationSpectralObject_H_isZero_of_epi_f B
    hzTop (-(t : ℤ)) (hfEpi := hepi)

/-- A sufficiently late actual page is the canonical bottom-to-top term at
the same bidegree. Both inequalities are explicit and are earned from actual
completed-filtration degree coordinates. -/
@[no_expose]
noncomputable def partialTotalStablePageCanonicalGradedTermIso
    (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (hlower : (p : ℤ) + 1 ≤ r) (hupper : (q : ℤ) + 2 ≤ r) :
    ((B.partialTotalSpectralObject.spectralSequence
      Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page r hr).X (p, q) ≅
      B.partialTotalCanonicalGradedTerm (p + q) p := by
  let l₀ : EInt := ((p : ℤ) - r : ℤ)
  let l₁ := partialTotalHomologyPreviousIndex p
  let l₂ : EInt := (p : ℤ)
  let l₃ : EInt := ((p : ℤ) + r - 1 : ℤ)
  have h₀₁ : l₀ ≤ l₁ := by
    rw [show l₁ = (((p : ℤ) - (1 : ℤ) : ℤ) : EInt) from partialTotalHomologyPreviousIndex_eq_sub p]
    apply WithBotTop.coe_monotone
    omega
  have h₁₂ : l₁ ≤ l₂ := partialTotalHomologyPreviousIndex_le p
  have h₂₃ : l₂ ≤ l₃ := WithBotTop.coe_monotone (by omega)
  let n₀ : ℤ := -((p + q + 1 : ℕ) : ℤ)
  let n₁ : ℤ := -((p + q : ℕ) : ℤ)
  let n₂ : ℤ := -((p + q : ℕ) : ℤ) + 1
  have hLower : IsZero ((B.partialTotalSpectralObject.H n₂).obj (mk₁ (homOfLE (show (⊥ : EInt) ≤ l₀
      from bot_le)))) :=
    by exact spectralH_isZero_of_target_neg B ((p : ℤ) - r) (by omega) bot_le n₂
  have hUpper : IsZero ((B.partialTotalSpectralObject.H n₀).obj (mk₁ (homOfLE (show l₃ ≤ (⊤ : EInt)
      from le_top)))) := by
    exact spectralH_isZero_upper_toTop B r p q hupper
  have hdeg : n₁ = Abelian.SpectralObject.coreE₁IncreasingHomologicalNat.deg (p, q) :=
    (coreE₁IncreasingHomologicalNat_deg_eq p q).symm
  have hn₁ : n₀ + 1 = n₁ := by dsimp [n₀, n₁]; omega
  let ePage := B.partialTotalSpectralObject.spectralSequencePageXIso
    CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
    r hr (p, q) l₀ l₁ l₂ l₃ rfl (partialTotalHomologyPreviousIndex_eq_sub p) rfl rfl
    n₀ n₁ n₂ hdeg hn₁ rfl
  let eLower := B.partialTotalSpectralObject.isoMapFourδ₁Toδ₀'
    (⊥ : EInt) l₀ l₁ l₂ l₃ bot_le h₀₁ h₁₂ h₂₃ n₀ n₁ n₂ hLower
  let eUpper := B.partialTotalSpectralObject.isoMapFourδ₄Toδ₃'
    (⊥ : EInt) l₁ l₂ l₃ (⊤ : EInt) bot_le h₁₂ h₂₃ le_top n₀ n₁ n₂ hUpper
  exact ePage ≪≫ eLower.symm ≪≫ eUpper

/-- The sufficiently late actual page is the actual cokernel graded object
of total homology. No desired graded or convergence isomorphism is assumed. -/
noncomputable def partialTotalStablePageHomologyGradedIso
    (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (hlower : (p : ℤ) + 1 ≤ r) (hupper : (q : ℤ) + 2 ≤ r) :
    ((B.partialTotalSpectralObject.spectralSequence
      Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page r hr).X (p, q) ≅
      B.partialTotalHomologyGradedPiece (p + q) p :=
  B.partialTotalStablePageCanonicalGradedTermIso r hr p q hlower hupper ≪≫
    B.partialTotalCanonicalGradedTermIso (p + q) p

/-- Vanishing of an actual second-page object persists through every finite
number of successor pages of the same native sequence. -/
theorem isZero_partialTotalPage_add_two_of_isZero_secondPage
    (p q t : ℕ) (h : IsZero (((B.partialTotalSpectralObject.spectralSequence
      Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page 2).X (p, q))) :
    IsZero (((B.partialTotalSpectralObject.spectralSequence
      Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page ((t : ℤ) + 2)).X (p, q)) := by
  let E : CategoryTheory.SpectralSequence C
      (fun r : ℤ => ComplexShape.spectralSequenceNat ⟨-r, r - 1⟩) 1 :=
    B.partialTotalSpectralObject.spectralSequence
      Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
  change IsZero ((E.page 2).X (p, q)) at h
  change IsZero ((E.page ((t : ℤ) + 2)).X (p, q))
  induction t with
  | zero => exact h
  | succ t ih =>
    let P := E.page ((t : ℤ) + 2)
    have hH : IsZero (P.homology (p, q)) :=
      ShortComplex.isZero_homology_of_isZero_X₂ (P.sc (p, q)) ih
    let e := E.iso ((t : ℤ) + 2) (((t : ℤ) + 2) + 1) (p, q) rfl (by omega) ≪≫
      E.pageXIsoOfEq (p, q) (((t : ℤ) + 2) + 1) (((t + 1 : ℕ) : ℤ) + 2)
        (by omega) (by omega)
    exact hH.of_iso e.symm

end HomologicalComplex₂
