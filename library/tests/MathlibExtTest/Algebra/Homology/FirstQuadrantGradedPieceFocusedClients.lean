/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalStep
public import MathlibExt.Algebra.Homology.PartialTotalRow
public import MathlibExt.Algebra.Homology.FirstQuadrantGradedPieceCokernelIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic.NormNum

/-!
# Signed column quotients of a concrete two-by-two bicomplex

Both columns are the rational complex `ℚ —id→ ℚ`, and the horizontal map between them is
the identity chain map. Column one occupies cochain degrees `-2,-1`;
its quotient differential is negative identity. The quotient is nonzero in degree `-1`
and zero in degree `0`. The zero-stage native partial-total projection is an isomorphism.
The categorical cokernel projection followed by the column comparison is the original
column projection, with no prescribed-output assumption.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits HomologicalComplex₂
open scoped ZeroObject

namespace FirstQuadrantGradedPieceFocusedClients

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

private def verticalObjects : ℕ → C
  | 0 => Q
  | 1 => Q
  | _ + 2 => 0

private def verticalDifferential : (n : ℕ) → verticalObjects (n + 1) ⟶ verticalObjects n
  | 0 => 𝟙 Q
  | _ + 1 => 0

private abbrev vertical : ChainComplex C ℕ :=
  ChainComplex.of verticalObjects verticalDifferential (by
    intro n
    cases n <;> exact zero_comp)

private def horizontalObjects : ℕ → ChainComplex C ℕ
  | 0 => vertical
  | 1 => vertical
  | _ + 2 => 0

private def horizontalDifferential :
    (n : ℕ) → horizontalObjects (n + 1) ⟶ horizontalObjects n
  | 0 => 𝟙 vertical
  | _ + 1 => 0

private abbrev B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of horizontalObjects horizontalDifferential (by
    intro n
    cases n <;> exact zero_comp)

private lemma column_one_d : (B.X 1).d 1 0 = 𝟙 Q := by
  have hd : ChainComplex.of.d verticalObjects verticalDifferential (0 + 1) 0 =
      verticalDifferential 0 :=
    ChainComplex.of_d verticalObjects verticalDifferential 0
  exact hd

private abbrev column := horizontalDirectColumnCochain B 1
private abbrev lowerCoordinate : column.X (-2) ≅ Q :=
  horizontalDirectColumnCochainXIso B 1 1
private abbrev upperCoordinate : column.X (-1) ≅ Q :=
  horizontalDirectColumnCochainXIso B 1 0

private lemma column_signed :
    lowerCoordinate.inv ≫ column.d (-2) (-1) ≫ upperCoordinate.hom = -(𝟙 Q) := by
  have h := horizontalDirectColumnCochainXIso_inv_d_hom B 1 0
  rw [column_one_d] at h
  have hε : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (1, 1) = (-1 : ℤˣ) := rfl
  rw [hε] at h
  have hsign : (-1 : ℤˣ) • (𝟙 Q) = -(𝟙 Q) := by
    change (-1 : ℤ) • (𝟙 Q) = -(𝟙 Q)
    exact neg_one_zsmul (𝟙 Q)
  exact Eq.trans h hsign

private lemma column_signed_value :
    upperCoordinate.hom.hom
      ((column.d (-2) (-1)).hom (lowerCoordinate.inv.hom (1 : ℚ))) = (-1 : ℚ) := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) column_signed
  change upperCoordinate.hom.hom
    ((column.d (-2) (-1)).hom (lowerCoordinate.inv.hom (1 : ℚ))) = (-1 : ℚ) at h
  exact h

example : (B.partialTotalStepCochainShortComplex 0).ShortExact :=
  B.partialTotalStepCochainShortExact 0

example : (B.partialTotalStepCochainShortComplex 1).ShortExact :=
  B.partialTotalStepCochainShortExact 1

example : lowerCoordinate.inv ≫ column.d (-2) (-1) ≫ upperCoordinate.hom = -(𝟙 Q) :=
  column_signed

example : lowerCoordinate.inv ≫ column.d (-2) (-1) ≫ upperCoordinate.hom ≠ 𝟙 Q := by
  intro h
  have hx := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) (column_signed.symm.trans h)
  change (-1 : ℚ) = 1 at hx
  norm_num at hx

private abbrev filtrationMap := horizontalFirstPageFiltrationMap B 1
private abbrev quotient := cokernel filtrationMap
private abbrev κ : quotient ≅ column := horizontalFirstPageCokernelIso B 1
private abbrev κEval (i : ℤ) : quotient.X i ≅ column.X i where
  hom := κ.hom.f i
  inv := κ.inv.f i
  hom_inv_id := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom κ.hom_inv_id i
  inv_hom_id := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom κ.inv_hom_id i
private abbrev quotientCoordinate : quotient.X (-1) ≅ Q :=
  κEval (-1) ≪≫ upperCoordinate
private def quotientOne : quotient.X (-1) := quotientCoordinate.inv.hom (1 : ℚ)
private def quotientSource : quotient.X (-2) :=
  (κEval (-2)).inv.hom (lowerCoordinate.inv.hom (1 : ℚ))

private lemma quotient_one_coordinate : quotientCoordinate.hom.hom quotientOne = 1 := by
  change (quotientCoordinate.inv ≫ quotientCoordinate.hom).hom (1 : ℚ) = (1 : ℚ)
  exact congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) quotientCoordinate.inv_hom_id

private lemma quotient_source_map :
    (κ.hom.f (-2)).hom quotientSource = lowerCoordinate.inv.hom (1 : ℚ) := by
  let e : quotient.X (-2) ≅ column.X (-2) := κEval (-2)
  let x : column.X (-2) := lowerCoordinate.inv.hom (1 : ℚ)
  change e.hom.hom (e.inv.hom x) = x
  have h := congrArg (fun f : column.X (-2) ⟶ column.X (-2) => f.hom x) e.inv_hom_id
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

example : quotientCoordinate.hom.hom quotientOne = (1 : ℚ) := quotient_one_coordinate

example : quotientOne ≠ 0 := by
  intro h
  have hx := congrArg quotientCoordinate.hom.hom h
  have hzero : quotientCoordinate.hom.hom (0 : quotient.X (-1)) = (0 : ℚ) :=
    map_zero quotientCoordinate.hom.hom
  have hbad : (1 : ℚ) = 0 := quotient_one_coordinate.symm.trans (hx.trans hzero)
  exact one_ne_zero hbad

example : IsZero (quotient.X 0) := by
  have hcolumn : IsZero (column.X 0) :=
    horizontalDirectColumnCochain_isZero_X_of_lt B 1 0 (by norm_num)
  exact IsZero.of_iso hcolumn (κEval 0)

example : quotientCoordinate.hom.hom ((quotient.d (-2) (-1)).hom quotientSource) = -1 := by
  have h := congrArg
    (fun f : quotient.X (-2) ⟶ column.X (-1) => f.hom quotientSource)
    (κ.hom.comm (-2) (-1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have hx := congrArg upperCoordinate.hom.hom h
  change upperCoordinate.hom.hom
      ((column.d (-2) (-1)).hom ((κ.hom.f (-2)).hom quotientSource)) =
    quotientCoordinate.hom.hom ((quotient.d (-2) (-1)).hom quotientSource) at hx
  rw [quotient_source_map] at hx
  exact hx.symm.trans column_signed_value

example : IsIso (B.partialTotalStepCochainShortComplex 0).g := by
  have h := B.partialTotalStepCochainShortExact 0
  have hf : (B.partialTotalStepCochainShortComplex 0).f = 0 := by
    change (ComplexShape.embeddingDownNat.extendFunctor C).map
      (B.partialTotalStepShortComplex 0).f = 0
    rw [B.partialTotalStepShortComplex_f_zero, Functor.map_zero]
  haveI : Mono (B.partialTotalStepCochainShortComplex 0).g := h.exact.mono_g hf
  haveI : Epi (B.partialTotalStepCochainShortComplex 0).g := h.epi_g
  exact isIso_of_mono_of_epi _

example : cokernel.π filtrationMap ≫ κ.hom =
    horizontalCompleteDirectColumnProjectionMap B 1 := by
  change cokernel.π filtrationMap ≫ horizontalFirstPageCokernelToDirectColumn B 1 = _
  exact cokernel.π_desc _ _ _

/-- The actual degree `-1` stage input has values `2` and `3` in its two cell inclusions. -/
private def mixedInput :
    ((horizontalCompleteFiltrationCochainDiagram B).obj
      (horizontalFirstPageUpperIndex 1)).X (-1) :=
  ((horizontalCompleteFiltrationCochainUpperIso B 1).inv.f (-1)).hom
    (((horizontalFilteredTotalComplex B 1).extendXIso
      ComplexShape.embeddingDownNat (i := 1) (i' := -1) rfl).inv.hom
      ((horizontalFilteredTotalι B 1 1 ⟨⟨(0, 1), rfl⟩, by decide⟩).hom (2 : ℚ) +
        (horizontalFilteredTotalι B 1 1 (horizontalFilteredTopIndex 1 0)).hom (3 : ℚ)))

private lemma mixedInput_projection_read :
    upperCoordinate.hom.hom
      (((horizontalCompleteDirectColumnProjectionMap B 1).f (-1)).hom mixedInput) = (3 : ℚ) := by
  let U := horizontalCompleteFiltrationCochainUpperIso B 1
  let E := (horizontalFilteredTotalComplex B 1).extendXIso
    ComplexShape.embeddingDownNat (i := 1) (i' := -1) rfl
  let P : (horizontalFilteredTotalComplex B 1).X 1 ⟶ Q := horizontalFilteredTopProjection B 1 0
  let r := (horizontalCompleteDirectColumnProjectionMap B 1).f (-1)
  have hU := HomologicalComplex.congr_hom U.inv_hom_id (-1)
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hU
  have hmap : r = (horizontalDirectColumnProjectionMap B 1).f (-1) :=
    HomologicalComplex.congr_hom (horizontalCompleteDirectColumnProjectionMap_eq B 1) (-1)
  have hcomponent : (horizontalDirectColumnProjectionMap B 1).f (-1) =
      U.hom.f (-1) ≫ E.hom ≫ P ≫ upperCoordinate.inv := by
    change horizontalDirectColumnProjection B 1 (-1) =
      horizontalDirectColumnProjectionComponent B 1 0
    exact horizontalDirectColumnProjection_eq_component B 1 0
  have hread :
      r ≫ upperCoordinate.hom = U.hom.f (-1) ≫ E.hom ≫ P := by
    refine Eq.trans (congrArg (fun f => f ≫ upperCoordinate.hom) (Eq.trans hmap hcomponent)) ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hUread : U.inv.f (-1) ≫ (U.hom.f (-1) ≫ (E.hom ≫ P)) = E.hom ≫ P :=
    Eq.trans (Category.assoc (U.inv.f (-1)) (U.hom.f (-1)) (E.hom ≫ P)).symm
      (Eq.trans (congrArg (fun f => f ≫ (E.hom ≫ P)) hU) (Category.id_comp _))
  have hreader : E.inv ≫ U.inv.f (-1) ≫ r ≫ upperCoordinate.hom = P :=
    Eq.trans (congrArg (fun f => E.inv ≫ U.inv.f (-1) ≫ f) hread)
      (Eq.trans (congrArg (fun f => E.inv ≫ f) hUread) (E.inv_hom_id_assoc P))
  let lower : Q ⟶ (horizontalFilteredTotalComplex B 1).X 1 :=
    horizontalFilteredTotalι B 1 1 ⟨⟨(0, 1), rfl⟩, by decide⟩
  let top : Q ⟶ (horizontalFilteredTotalComplex B 1).X 1 :=
    horizontalFilteredTotalι B 1 1 (horizontalFilteredTopIndex 1 0)
  have hOld : lower ≫ P = 0 :=
    horizontalFilteredTotalι_topProjection_of_lt B 1 0
      ⟨⟨(0, 1), rfl⟩, by decide⟩ (by decide)
  have hTop : top ≫ P = 𝟙 Q := horizontalFilteredTopι_topProjection B 1 0
  have hOldValue : P.hom (lower.hom (2 : ℚ)) = (0 : ℚ) :=
    congrArg (fun f : Q ⟶ Q => f.hom (2 : ℚ)) hOld
  have hTopValue : P.hom (top.hom (3 : ℚ)) = (3 : ℚ) :=
    congrArg (fun f : Q ⟶ Q => f.hom (3 : ℚ)) hTop
  let x := lower.hom (2 : ℚ) + top.hom (3 : ℚ)
  have hsum : P.hom x = (3 : ℚ) := by
    change P.hom (lower.hom (2 : ℚ) + top.hom (3 : ℚ)) = (3 : ℚ)
    rw [map_add, hOldValue, hTopValue, zero_add]
  change (E.inv ≫ U.inv.f (-1) ≫ r ≫ upperCoordinate.hom).hom x = (3 : ℚ)
  exact Eq.trans (congrArg (fun f => f.hom x) hreader) hsum

private lemma mixedInput_cokernel_read :
    upperCoordinate.hom.hom ((κ.hom.f (-1)).hom
      (((cokernel.π filtrationMap).f (-1)).hom mixedInput)) = (3 : ℚ) := by
  have h := congrArg
    (fun f : (horizontalCompleteFiltrationCochainDiagram B).obj
      (horizontalFirstPageUpperIndex 1) ⟶ column => f.f (-1))
    (horizontalFirstPageCokernelIso_π B 1)
  simp only [HomologicalComplex.comp_f] at h
  have hv := congrArg
    (fun f : ((horizontalCompleteFiltrationCochainDiagram B).obj
      (horizontalFirstPageUpperIndex 1)).X (-1) ⟶ column.X (-1) =>
        upperCoordinate.hom.hom (f.hom mixedInput)) h
  change upperCoordinate.hom.hom ((κ.hom.f (-1)).hom
    (((cokernel.π filtrationMap).f (-1)).hom mixedInput)) =
      upperCoordinate.hom.hom
        (((horizontalCompleteDirectColumnProjectionMap B 1).f (-1)).hom mixedInput) at hv
  exact hv.trans mixedInput_projection_read

/-- The original cokernel factor reads the `(1,0)` value `3`.
The unequal `(0,1)` value `2` provides the coordinate control. -/
example :
    upperCoordinate.hom.hom ((κ.hom.f (-1)).hom
      (((cokernel.π filtrationMap).f (-1)).hom mixedInput)) = (3 : ℚ) ∧
    upperCoordinate.hom.hom ((κ.hom.f (-1)).hom
      (((cokernel.π filtrationMap).f (-1)).hom mixedInput)) ≠ (2 : ℚ) := by
  constructor
  · exact mixedInput_cokernel_read
  · intro h
    have hbad : (3 : ℚ) = (2 : ℚ) := mixedInput_cokernel_read.symm.trans h
    norm_num at hbad

end FirstQuadrantGradedPieceFocusedClients
