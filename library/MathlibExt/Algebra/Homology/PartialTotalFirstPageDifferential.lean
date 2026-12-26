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

public import MathlibExt.Algebra.Homology.PartialTotalFirstPage
public import MathlibExt.Algebra.Homology.PartialTotalConnectingHorizontal
public import MathlibExt.Algebra.Homology.PartialTotalAdjacentCore
public import MathlibExt.Algebra.Homology.SpectralObject.FirstPageIndexChange

/-!
# First-page differentials in signed-row homology

For a first-quadrant bicomplex `B` in an abelian category, the first page of the partial-total
spectral sequence has differential of bidegree `(-1, 0)`. Conjugating this differential by the
signed-row homology coordinates gives a map from `H_(m+1+q)(B.totalRow (m+1))` to
`H_(m+q)(B.totalRow m)`.

The transported map is the successor-step connecting morphism followed by the preceding-row
quotient, and is also the homology map of the actual horizontal row cocycle. Thus the first-page
differential is computed by the original horizontal bicomplex differential in signed-row
coordinates (Weibel, *An Introduction to Homological Algebra*, §5.6). Every outgoing differential
from column zero vanishes because its target would have negative column index.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

local notation "core" =>
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- Successor columns are related by the first-page shape.

The increasing homological core has first-page differential shape `(-1, 0)`. Thus `(m + 1, q)`
and `(m, q)` are related for every pair of natural indices `m` and `q`. -/
theorem coreE₁IncreasingHomologicalNat_rel_succ (m q : ℕ) :
    (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).Rel
      (m + 1, q) (m, q) := by
  simp only [ComplexShape.spectralSequenceNat_rel_iff]
  constructor <;> omega

/-- First-page differential transported between adjacent row homologies.

For a first-quadrant bicomplex, conjugate the first-page differential from `(m + 1, q)` to
`(m, q)` by the first-page row isomorphisms. This gives `H_(m+1+q)(B.totalRow (m+1)) ⟶
H_(m+q)(B.totalRow m)`. -/
noncomputable def partialTotalE₁RowDifferential (m q : ℕ) :
    (B.totalRow (m + 1)).homology (m + 1 + q) ⟶
      (B.totalRow m).homology (m + q) :=
  (B.partialTotalSpectralSequenceFirstPageRowIso (m + 1) q).inv ≫
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).d
      (m + 1, q) (m, q) ≫
    (B.partialTotalSpectralSequenceFirstPageRowIso m q).hom

/-- First-page differential recovered from its row coordinates.

The differential from `(m + 1, q)` to `(m, q)` is the source row-coordinate isomorphism
followed by `B.partialTotalE₁RowDifferential m q` and the inverse target row-coordinate
isomorphism. -/
theorem partialTotalSpectralSequenceFirstPage_d_eq (m q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).d
        (m + 1, q) (m, q) =
      (B.partialTotalSpectralSequenceFirstPageRowIso (m + 1) q).hom ≫
        B.partialTotalE₁RowDifferential m q ≫
        (B.partialTotalSpectralSequenceFirstPageRowIso m q).inv := by
  simp only [partialTotalE₁RowDifferential, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem partialTotalE₁SuccessorConeComparison (m q : ℕ) :
    let X := B.partialTotalSpectralObject
    let S := B.partialTotalStepCochainShortComplex (m + 1)
    let n : ℤ := (core).deg (m + 1, q)
    let hi := partialTotalE₁MiddleIndex m q
    let idx := CategoryTheory.Abelian.SpectralObject.firstPageIndexArrowIso
      core (m + 1, q) ((core).i₂ (m, q)) ((core).i₂ (m + 1, q)) hi rfl
    let idxC := CategoryTheory.Abelian.SpectralObject.firstPageMappedIndexArrowIso
      B.partialTotalCochainFiltration core (m + 1, q)
        ((core).i₂ (m, q)) ((core).i₂ (m + 1, q)) hi rfl
    let eC := idxC ≪≫ B.partialTotalE₁CochainStepIso (m + 1) q
    let E := HomotopyCategory.spectralObjectMappingCone C
    let F := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
    let A := E.mapHomologicalFunctor F
    let ν := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n
    let h₁ := (X.H n).mapIso idx ≪≫ B.partialTotalSpectralObjectHStepIso (m + 1) q
    (A.H n).map eC.hom ≫ ν.hom.app (CochainComplex.mappingCone S.f) = h₁.hom := by
  intro X S n hi idx idxC eC E F A ν h₁
  let g := B.partialTotalCochainFiltration.map
    (homOfLE ((core).le₁₂' (m + 1, q) hi rfl))
  let oldf := B.partialTotalCochainFiltration.map
    (homOfLE ((core).le₁₂ (m + 1, q)))
  let α : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone oldf :=
    (HomotopyCategory.composableArrowsFunctor C).map idxC.hom
  let α₀ : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone oldf :=
    (HomotopyCategory.composableArrowsFunctor C).map
      ((B.partialTotalCochainFiltration.mapComposableArrows 1).map idx.hom)
  let β : CochainComplex.mappingCone oldf ⟶ CochainComplex.mappingCone S.f :=
    (HomotopyCategory.composableArrowsFunctor C).map
      (B.partialTotalE₁CochainStepIso (m + 1) q).hom
  let φ : CochainComplex.mappingCone g ⟶ CochainComplex.mappingCone S.f :=
    (HomotopyCategory.composableArrowsFunctor C).map eC.hom
  have hidx : α = α₀ := by
    dsimp only [α, α₀, idxC,
      CategoryTheory.Abelian.SpectralObject.firstPageMappedIndexArrowIso]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
      CochainComplex.mappingCone.mapComposableArrowsObjMk₁Iso_hom,
      CochainComplex.mappingCone.mapComposableArrowsObjMk₁Iso_inv,
      Category.id_comp, Category.comp_id]
    rfl
  have ht₀ : (X.H n).map idx.hom ≫ ν.hom.app (CochainComplex.mappingCone oldf) =
      ν.hom.app (CochainComplex.mappingCone g) ≫
        HomologicalComplex.homologyMap α₀ n :=
    (B.partialTotalSpectralObjectHNatIso n).hom.naturality idx.hom
  have ht : (X.H n).map idx.hom ≫ ν.hom.app (CochainComplex.mappingCone oldf) =
      ν.hom.app (CochainComplex.mappingCone g) ≫
        HomologicalComplex.homologyMap α n :=
    ht₀.trans (congrArg
      (fun z => ν.hom.app (CochainComplex.mappingCone g) ≫ z)
      (congrArg (fun f => HomologicalComplex.homologyMap f n) hidx.symm))
  have hφ : φ = α ≫ β :=
    (HomotopyCategory.composableArrowsFunctor C).map_comp idxC.hom
      (B.partialTotalE₁CochainStepIso (m + 1) q).hom
  have hφH : HomologicalComplex.homologyMap φ n =
      HomologicalComplex.homologyMap α n ≫ HomologicalComplex.homologyMap β n :=
    (congrArg (fun f => HomologicalComplex.homologyMap f n) hφ).trans
      (HomologicalComplex.homologyMap_comp α β n)
  have hν : (A.H n).map eC.hom ≫ ν.hom.app (CochainComplex.mappingCone S.f) =
      ν.hom.app (CochainComplex.mappingCone g) ≫
        HomologicalComplex.homologyMap φ n := ν.hom.naturality φ
  have hv : h₁.hom = (X.H n).map idx.hom ≫
      ν.hom.app (CochainComplex.mappingCone oldf) ≫
        HomologicalComplex.homologyMap β n := rfl
  calc
    (A.H n).map eC.hom ≫ ν.hom.app (CochainComplex.mappingCone S.f) =
        ν.hom.app (CochainComplex.mappingCone g) ≫
          HomologicalComplex.homologyMap φ n := hν
    _ = ν.hom.app (CochainComplex.mappingCone g) ≫
        (HomologicalComplex.homologyMap α n ≫ HomologicalComplex.homologyMap β n) :=
      congrArg (fun z => ν.hom.app (CochainComplex.mappingCone g) ≫ z) hφH
    _ = (ν.hom.app (CochainComplex.mappingCone g) ≫
        HomologicalComplex.homologyMap α n) ≫ HomologicalComplex.homologyMap β n :=
      (Category.assoc _ _ _).symm
    _ = ((X.H n).map idx.hom ≫ ν.hom.app (CochainComplex.mappingCone oldf)) ≫
        HomologicalComplex.homologyMap β n :=
      congrArg (fun z => z ≫ HomologicalComplex.homologyMap β n) ht.symm
    _ = (X.H n).map idx.hom ≫ ν.hom.app (CochainComplex.mappingCone oldf) ≫
        HomologicalComplex.homologyMap β n := Category.assoc _ _ _
    _ = h₁.hom := hv.symm

set_option backward.isDefEq.respectTransparency false in
/-- The first-page row differential equals the successor connecting morphism
followed by the preceding-row quotient, in signed-row homology coordinates,
for every natural bidegree. -/
theorem partialTotalE₁RowDifferential_eq_connectingDifferential (m q : ℕ) :
    B.partialTotalE₁RowDifferential m q = B.partialTotalE₁ConnectingDifferential m q := by
  let X := B.partialTotalSpectralObject
  let S := B.partialTotalStepCochainShortComplex (m + 1)
  let T := B.partialTotalStepCochainShortComplex m
  let a := B.partialTotalAdjacentStepCochainIso m
  let n : ℤ := (core).deg (m + 1, q)
  let n' : ℤ := (core).deg (m, q)
  have hnn' : n + 1 = n' := by
    dsimp only [n, n', CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
    simp only [Nat.cast_add, Nat.cast_one]
    omega
  let hi := partialTotalE₁MiddleIndex m q
  let idx := CategoryTheory.Abelian.SpectralObject.firstPageIndexArrowIso
    core (m + 1, q) ((core).i₂ (m, q)) ((core).i₂ (m + 1, q)) hi rfl
  let idxC := CategoryTheory.Abelian.SpectralObject.firstPageMappedIndexArrowIso
    B.partialTotalCochainFiltration core (m + 1, q)
      ((core).i₂ (m, q)) ((core).i₂ (m + 1, q)) hi rfl
  let f := B.partialTotalCochainFiltration.map (homOfLE ((core).le₁₂ (m, q)))
  let g := B.partialTotalCochainFiltration.map
    (homOfLE ((core).le₁₂' (m + 1, q) hi rfl))
  let e₀ := B.partialTotalE₁CochainStepIso m q
  let eC := idxC ≪≫ B.partialTotalE₁CochainStepIso (m + 1) q
  let e₁ : ComposableArrows.mk₁ g ≅ ComposableArrows.mk₁ (a.inv ≫ S.f) :=
    ComposableArrows.isoMk₁ ((eC.app 0) ≪≫ a) (eC.app 1) (by
      have h := ComposableArrows.naturality' eC.hom 0 1
      change g ≫ (eC.app 1).hom = (eC.app 0).hom ≫ S.f at h
      change g ≫ (eC.app 1).hom =
        ((eC.app 0).hom ≫ a.hom) ≫ (a.inv ≫ S.f)
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      exact h)
  have hmid : e₀.hom.app 1 = e₁.hom.app 0 := by
    change (e₀.app 1).hom =
      ((idxC.app 0).hom ≫
        ((B.partialTotalE₁CochainStepIso (m + 1) q).app 0).hom) ≫ a.hom
    rw [CategoryTheory.Abelian.SpectralObject.firstPageMappedIndexArrowIso_app_zero,
      Category.assoc]
    exact (B.partialTotalE₁CochainMiddleChart m q).symm
  let E := HomotopyCategory.spectralObjectMappingCone C
  let F := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  let A := E.mapHomologicalFunctor F
  let γ := CochainComplex.mappingCone.middleIsoCone S T a
  let ν := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n
  let ν' := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n'
  let v₁ : (A.H n).obj (ComposableArrows.mk₁ (a.inv ≫ S.f)) ≅
      (CochainComplex.mappingCone (a.inv ≫ S.f)).homology n := ν.app _
  let v₀ : (A.H n').obj (ComposableArrows.mk₁ T.f) ≅
      (CochainComplex.mappingCone T.f).homology n' := ν'.app _
  let c' := H.shiftMap (CochainComplex.mappingConeCompTriangle T.f
    (a.inv ≫ S.f)).mor₃ n n' (by omega)
  let c := HomologicalComplex.homologyMap γ.inv n ≫ c'
  let h₁ := (X.H n).mapIso idx ≪≫ B.partialTotalSpectralObjectHStepIso (m + 1) q
  let h₀ := B.partialTotalSpectralObjectHStepIso m q
  let r₁ := B.partialTotalStepE₁HomologyIso (m + 1) q
  let r₀ := B.partialTotalStepE₁HomologyIso m q
  let db := X.δ (homOfLE ((core).le₁₂ (m, q)))
    (homOfLE ((core).le₁₂' (m + 1, q) hi rfl)) n n' hnn'
  have hcomp : e₁ ≪≫ CochainComplex.mappingCone.middleIsoArrow S T a = eC := by
    apply Iso.ext
    apply NatTrans.ext
    funext k
    fin_cases k
    · change ((eC.app 0).hom ≫ a.hom) ≫ a.inv = eC.hom.app 0
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.app_hom]
    · change (eC.app 1).hom ≫ 𝟙 _ = eC.hom.app 1
      simp only [Category.comp_id, Iso.app_hom]
  have h₁C : (A.H n).map eC.hom ≫ ν.hom.app (CochainComplex.mappingCone S.f) =
      h₁.hom := B.partialTotalE₁SuccessorConeComparison m q
  have h₁nat : (A.H n).map e₁.hom ≫ v₁.hom =
      h₁.hom ≫ HomologicalComplex.homologyMap γ.inv n := by
    let u := CochainComplex.mappingCone.middleIsoArrow S T a
    have hc := congrArg Iso.hom hcomp
    simp only [Iso.trans_hom] at hc
    have he : e₁.hom = eC.hom ≫ u.inv := by
      apply (cancel_mono u.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hc
    have hν : (A.H n).map u.inv ≫ v₁.hom =
        ν.hom.app (CochainComplex.mappingCone S.f) ≫
          HomologicalComplex.homologyMap γ.inv n := by
      let ψ := (HomotopyCategory.composableArrowsFunctor C).map u.inv
      change (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map ψ) ≫
          ν.hom.app (CochainComplex.mappingCone (a.inv ≫ S.f)) =
        ν.hom.app (CochainComplex.mappingCone S.f) ≫
          (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map ψ
      exact ν.hom.naturality ψ
    rw [he, Functor.map_comp, Category.assoc, hν, ← Category.assoc, h₁C]
  have h₀nat : (A.H n').map e₀.hom ≫ v₀.hom = h₀.hom := by
    let φ := (HomotopyCategory.composableArrowsFunctor C).map e₀.hom
    change (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n').map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ) ≫
        ν'.hom.app (CochainComplex.mappingCone T.f) =
      ν'.hom.app (CochainComplex.mappingCone f) ≫ HomologicalComplex.homologyMap φ n'
    exact ν'.hom.naturality φ
  have hδ : (A.H n).map e₁.hom ≫ A.δ T.f (a.inv ≫ S.f) n n' hnn' =
      A.δ f g n n' hnn' ≫ (A.H n').map e₀.hom :=
    A.δ_naturality f g T.f (a.inv ≫ S.f) e₀.hom e₁.hom n n' hmid hnn'
  have hs : A.δ T.f (a.inv ≫ S.f) n n' hnn' = v₁.hom ≫ c' ≫ v₀.inv := by
    change F.homologySequenceδ
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle T.f (a.inv ≫ S.f)))
        n n' hnn' = _
    exact CochainComplex.homologySequenceδ_quotient_mapTriangle_obj _ n n' hnn'
  have hb : db = A.δ f g n n' hnn' := by
    simp [db, A, E, X, f, g, partialTotalSpectralObject, partialTotalHomotopySpectralObject,
      CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctor_δ,
      CategoryTheory.Functor.homologySequenceδ, CategoryTheory.Triangulated.SpectralObject.precomp,
      CategoryTheory.Triangulated.SpectralObject.triangle,
      CategoryTheory.Triangulated.SpectralObject.δ,
      CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso,
      HomotopyCategory.spectralObjectMappingCone,
      HomotopyCategory.composableArrowsFunctor, ComposableArrows.isoMk₁,
      CochainComplex.mappingCone.map_id]
    rfl
  have hs' : v₁.hom ≫ c' = A.δ T.f (a.inv ≫ S.f) n n' hnn' ≫ v₀.hom := by
    rw [hs]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hinterval : h₁.hom ≫ c = db ≫ h₀.hom := by
    dsimp only [c]
    rw [← Category.assoc, ← h₁nat, Category.assoc, hs', reassoc_of% hδ, h₀nat, ← hb]
  let x₁ := X.spectralSequenceFirstPageXIso core (m + 1, q)
    ((core).i₂ (m, q)) ((core).i₂ (m + 1, q)) hi rfl n rfl
  let x₀ := X.spectralSequenceFirstPageXIso core (m, q)
    ((core).i₁ (m, q)) ((core).i₂ (m, q)) rfl rfl n' rfl
  have hrow : x₁ ≪≫ h₁ ≪≫ r₁ =
      B.partialTotalSpectralSequenceFirstPageRowIso (m + 1) q := by
    apply Iso.ext
    dsimp only [x₁, h₁, partialTotalSpectralSequenceFirstPageRowIso]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [CategoryTheory.Abelian.SpectralObject.spectralSequenceFirstPageXIso_indexArrow_hom_assoc]
  have hd : ((X.spectralSequence core).page 1).d (m + 1, q) (m, q) =
      x₁.hom ≫ db ≫ x₀.inv := by
    exact X.spectralSequence_first_page_d_eq core (m + 1, q) (m, q)
      (coreE₁IncreasingHomologicalNat_rel_succ m q)
      ((core).i₁ (m, q)) ((core).i₂ (m, q)) ((core).i₂ (m + 1, q))
      rfl hi rfl n n' rfl hnn'
  have hdb : db = h₁.hom ≫ c ≫ h₀.inv := by
    apply (cancel_mono h₀.hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hinterval.symm
  have hraw : B.partialTotalE₁RowDifferential m q = r₁.inv ≫ c ≫ r₀.hom := by
    rw [partialTotalE₁RowDifferential, ← hrow]
    change (x₁ ≪≫ h₁ ≪≫ r₁).inv ≫ ((X.spectralSequence core).page 1).d
      (m + 1, q) (m, q) ≫ (x₀ ≪≫ h₀ ≪≫ r₀).hom = _
    simp only [Iso.trans_inv, Iso.trans_hom, hd, hdb, Category.assoc, Iso.inv_hom_id_assoc]
  have hnNat : -((m + 1 + q : ℕ) : ℤ) = n := by
    dsimp only [n, CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
    omega
  have hnNat' : -((m + q : ℕ) : ℤ) = n' := by
    dsimp only [n', CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat]
    omega
  have hcone : c ≫ r₀.hom = r₁.hom ≫ B.partialTotalE₁ConnectingDifferential m q := by
    let _ : QuasiIso (CochainComplex.mappingCone.descShortComplex S) :=
      CochainComplex.mappingCone.quasiIso_descShortComplex
        (B.partialTotalStepCochainShortExact (m + 1))
    let _ : QuasiIso (CochainComplex.mappingCone.descShortComplex T) :=
      CochainComplex.mappingCone.quasiIso_descShortComplex
        (B.partialTotalStepCochainShortExact m)
    have hinr (i : ℤ) :
        HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr T.f) i ≫
            HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex T) i =
          HomologicalComplex.homologyMap T.g i := by
      rw [← HomologicalComplex.homologyMap_comp,
        CochainComplex.mappingCone.inr_descShortComplex]
    have htransport (i i' : ℤ)
        (hi : -((m + 1 + q : ℕ) : ℤ) = i) (hi' : -((m + q : ℕ) : ℤ) = i')
        (hii' : i + 1 = i') :
        HomologicalComplex.homologyMap γ.inv i ≫
            H.shiftMap (CochainComplex.mappingConeCompTriangle T.f (a.inv ≫ S.f)).mor₃
              i i' (by omega) ≫
            (asIso (HomologicalComplex.homologyMap
                (CochainComplex.mappingCone.descShortComplex T) i') ≪≫
              HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso m) i' ≪≫
              (B.totalRow m).extendHomologyIso ComplexShape.embeddingDownNat
                (show ComplexShape.embeddingDownNat.f (m + q) = i' from hi')).hom =
          (asIso (HomologicalComplex.homologyMap
              (CochainComplex.mappingCone.descShortComplex S) i) ≪≫
            HomologicalComplex.homologyMapIso (B.partialTotalStepCochainX₃Iso (m + 1)) i ≪≫
            (B.totalRow (m + 1)).extendHomologyIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f (m + 1 + q) = i from hi)).hom ≫
              B.partialTotalE₁ConnectingDifferential m q := by
      subst i
      subst i'
      rw [CochainComplex.mappingCone.middleIsoCone_compTriangle_homology_assoc S T
        (B.partialTotalStepCochainShortExact (m + 1)) a _ _ hii']
      dsimp only [partialTotalE₁ConnectingDifferential]
      simp only [Iso.trans_hom, asIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
      simp only [HomologicalComplex.homologyMapIso_hom]
      rw [reassoc_of% (hinr (-((m + q : ℕ) : ℤ)))]
    simpa only [c, c', r₀, r₁, partialTotalStepE₁HomologyIso, Category.assoc] using
      htransport n n' hnNat hnNat' hnn'
  rw [hraw, hcone]
  simp only [Iso.inv_hom_id_assoc]

/-- The transported first-page map is the homology map of the original
horizontal row cocycle, with the original signed-row convention. -/
theorem partialTotalE₁RowDifferential_eq_horizontalRowHomology (m q : ℕ) :
    B.partialTotalE₁RowDifferential m q = B.partialTotalHorizontalRowHomology m q := by
  rw [B.partialTotalE₁RowDifferential_eq_connectingDifferential m q,
    B.partialTotalE₁ConnectingDifferential_eq_horizontalRowHomology m q]

/-- The actual first-page differential is induced by the horizontal
bicomplex differential under the earned signed-row homology coordinates. -/
theorem partialTotalSpectralSequenceFirstPage_d_eq_horizontalRowHomology (m q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).d
        (m + 1, q) (m, q) =
      (B.partialTotalSpectralSequenceFirstPageRowIso (m + 1) q).hom ≫
        B.partialTotalHorizontalRowHomology m q ≫
        (B.partialTotalSpectralSequenceFirstPageRowIso m q).inv := by
  rw [B.partialTotalSpectralSequenceFirstPage_d_eq m q,
    B.partialTotalE₁RowDifferential_eq_horizontalRowHomology m q]

/-- Every first-page differential out of column zero vanishes.

For any natural `q` and any target bidegree `pq'`, the first-page differential from `(0, q)`
to `pq'` is zero. The differential shape would require a predecessor column of zero. -/
theorem partialTotalSpectralSequenceFirstPage_d_zero
    (q : ℕ) (pq' : ℕ × ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).d
      (0, q) pq' = 0 := by
  apply HomologicalComplex.shape
  intro h
  simp only [ComplexShape.spectralSequenceNat_rel_iff] at h
  omega

end HomologicalComplex₂

end
