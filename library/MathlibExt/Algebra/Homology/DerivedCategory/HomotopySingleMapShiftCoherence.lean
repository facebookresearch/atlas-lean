/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.MapSingleShiftCoherence
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# The original homotopy singleton map respects shifts

The actual singleton comparison underlying the bounded source chart is
the native homotopy factorization followed by the class of the termwise
singleton comparison. Shifted-map naturality transports the physical
singleton square through that same quotient factorization.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The explicit map underlying the retained homotopy singleton chart
commutes with the actual shifted singleton map. -/
theorem mapHomotopySingle_shift_coherence (m a b : ℤ) (hab : m + a = b) (X : C) :
    ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app
        ((CochainComplex.singleFunctor C a).obj X) ≫
      (HomotopyCategory.quotient D (.up ℤ)).map
        ((singleMapHomologicalComplex F (.up ℤ) a).hom.app X)) ≫
      ((HomotopyCategory.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X) =
      ShiftedHom.map (((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X)
        (F.mapHomotopyCategory (.up ℤ)) ≫
        ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app
          ((CochainComplex.singleFunctor C b).obj X) ≫
        (HomotopyCategory.quotient D (.up ℤ)).map
          ((singleMapHomologicalComplex F (.up ℤ) b).hom.app X))⟦m⟧' := by
  let QC := HomotopyCategory.quotient C (.up ℤ)
  let QD := HomotopyCategory.quotient D (.up ℤ)
  let FC := F.mapHomologicalComplex (.up ℤ)
  let FH := F.mapHomotopyCategory (.up ℤ)
  let Ka := (CochainComplex.singleFunctor C a).obj X
  let Kb := (CochainComplex.singleFunctor C b).obj X
  let La := (CochainComplex.singleFunctor D a).obj (F.obj X)
  let Lb := (CochainComplex.singleFunctor D b).obj (F.obj X)
  let s : ShiftedHom Ka Kb m := ((CochainComplex.singleFunctors C).shiftIso m a b hab).inv.app X
  let t : ShiftedHom La Lb m :=
    ((CochainComplex.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X)
  let γa : FC.obj Ka ⟶ La := (singleMapHomologicalComplex F (.up ℤ) a).hom.app X
  let γb : FC.obj Kb ⟶ Lb := (singleMapHomologicalComplex F (.up ℤ) b).hom.app X
  let e : QC ⋙ FH ≅ FC ⋙ QD := F.mapHomotopyCategoryFactors (.up ℤ)
  have hc : ((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X =
      ShiftedHom.map s QC := by
    simp [HomotopyCategory.singleFunctors, SingleFunctors.postcomp, ShiftedHom.map, s, QC]
    rfl
  have hd : ((HomotopyCategory.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X) =
      ShiftedHom.map t QD := by
    simp [HomotopyCategory.singleFunctors, SingleFunctors.postcomp, ShiftedHom.map, t, QD]
    rfl
  have hγ : γa ≫ t = ShiftedHom.map s FC ≫ γb⟦m⟧' := by
    let S := (CochainComplex.singleFunctors C).postcomp FC
    let u : (FC.obj Kb)⟦m⟧ ≅ FC.obj Ka := (S.shiftIso m a b hab).app X
    let v : Lb⟦m⟧ ≅ La := ((CochainComplex.singleFunctors D).shiftIso m a b hab).app (F.obj X)
    let z : (FC.obj Kb)⟦m⟧ ⟶ Lb⟦m⟧ := γb⟦m⟧'
    let σ : Kb⟦m⟧ ⟶ Ka := ((CochainComplex.singleFunctors C).shiftIso m a b hab).hom.app X
    let κ : (FC.obj Kb)⟦m⟧ ⟶ FC.obj (Kb⟦m⟧) := (FC.commShiftIso m).inv.app Kb
    have hu : u.hom = κ ≫ FC.map σ := by
      change (S.shiftIso m a b hab).hom.app X = κ ≫ FC.map σ
      simp only [S, SingleFunctors.postcomp_shiftIso_hom_app]
      rfl
    have h : u.hom ≫ γa = z ≫ v.hom :=
      Eq.trans (congrArg (fun k : (FC.obj Kb)⟦m⟧ ⟶ FC.obj Ka => k ≫ γa) hu)
        (Eq.trans (Category.assoc κ (FC.map σ) γa) (F.mapSingle_shift_coherence m a b hab X))
    have hi : u.inv ≫ z = γa ≫ v.inv := by
      have hRight : u.hom ≫ γa ≫ v.inv = z :=
        Eq.trans (Category.assoc u.hom γa v.inv).symm
          (Eq.trans (congrArg (fun k : (FC.obj Kb)⟦m⟧ ⟶ La => k ≫ v.inv) h)
            (Eq.trans (Category.assoc z v.hom v.inv)
              (Eq.trans (congrArg (fun k : Lb⟦m⟧ ⟶ Lb⟦m⟧ => z ≫ k) v.hom_inv_id)
                (Category.comp_id z))))
      exact (cancel_epi u.hom).1 (Eq.trans (u.hom_inv_id_assoc z) hRight.symm)
    have hs : u.inv = ShiftedHom.map s FC := by
      change (S.shiftIso m a b hab).inv.app X = ShiftedHom.map s FC
      simp only [S, SingleFunctors.postcomp_shiftIso_inv_app, ShiftedHom.map] <;> rfl
    exact Eq.trans hi.symm
      (congrArg (fun k : ShiftedHom (FC.obj Ka) (FC.obj Kb) m => k ≫ z) hs)
  have hn : ShiftedHom.map s (QC ⋙ FH) ≫ (e.hom.app Kb)⟦m⟧' =
      e.hom.app Ka ≫ ShiftedHom.map s (FC ⋙ QD) := by
    simpa only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] using
      ShiftedHom.map_naturality s e.hom
  have ht : QD.map γa ≫ ShiftedHom.map t QD =
      ShiftedHom.map s (FC ⋙ QD) ≫ (QD.map γb)⟦m⟧' := by
    simp only [ShiftedHom.map, Functor.comp_map,
      Functor.commShiftIso_comp_hom_app, Category.assoc]
    rw [← QD.map_comp_assoc, hγ, QD.map_comp_assoc, QD.commShiftIso_hom_naturality]
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  let α : (QC ⋙ FH).obj Ka ⟶ (FC ⋙ QD).obj Ka := e.hom.app Ka
  let β : (QC ⋙ FH).obj Kb ⟶ (FC ⋙ QD).obj Kb := e.hom.app Kb
  let i : (FC ⋙ QD).obj Ka ⟶ QD.obj La := QD.map γa
  let j : (FC ⋙ QD).obj Kb ⟶ QD.obj Lb := QD.map γb
  let sc : ShiftedHom (QC.obj Ka) (QC.obj Kb) m :=
    ((HomotopyCategory.singleFunctors C).shiftIso m a b hab).inv.app X
  let sd : ShiftedHom (QD.obj La) (QD.obj Lb) m :=
    ((HomotopyCategory.singleFunctors D).shiftIso m a b hab).inv.app (F.obj X)
  let σ : ShiftedHom ((QC ⋙ FH).obj Ka) ((QC ⋙ FH).obj Kb) m := ShiftedHom.map s (QC ⋙ FH)
  let τ : ShiftedHom ((FC ⋙ QD).obj Ka) ((FC ⋙ QD).obj Kb) m := ShiftedHom.map s (FC ⋙ QD)
  let w : ShiftedHom (QD.obj La) (QD.obj Lb) m := ShiftedHom.map t QD
  have hSource : ShiftedHom.map sc FH = σ :=
    Eq.trans (congrArg (fun k : ShiftedHom (QC.obj Ka) (QC.obj Kb) m => ShiftedHom.map k FH) hc)
      (ShiftedHom.comp_map s QC FH).symm
  have hLeft : (α ≫ i) ≫ w = (α ≫ τ) ≫ j⟦m⟧' :=
    Eq.trans (Category.assoc α i w)
      (Eq.trans (congrArg (fun k : ShiftedHom ((FC ⋙ QD).obj Ka) (QD.obj Lb) m => α ≫ k) ht)
        (Category.assoc α τ (j⟦m⟧')).symm)
  have hMiddle : (α ≫ τ) ≫ j⟦m⟧' = (σ ≫ β⟦m⟧') ≫ j⟦m⟧' :=
    congrArg (fun k : ShiftedHom ((QC ⋙ FH).obj Ka) ((FC ⋙ QD).obj Kb) m =>
      k ≫ j⟦m⟧') hn.symm
  have hShiftComp : (β ≫ j)⟦m⟧' = β⟦m⟧' ≫ j⟦m⟧' :=
    (CategoryTheory.shiftFunctor (HomotopyCategory D (.up ℤ)) m).map_comp β j
  have hRight : (σ ≫ β⟦m⟧') ≫ j⟦m⟧' = σ ≫ (β ≫ j)⟦m⟧' :=
    Eq.trans (Category.assoc σ (β⟦m⟧') (j⟦m⟧'))
      (congrArg (fun k : ((QC ⋙ FH).obj Kb)⟦m⟧ ⟶ (QD.obj Lb)⟦m⟧ => σ ≫ k) hShiftComp.symm)
  change (α ≫ i) ≫ sd = ShiftedHom.map sc FH ≫ (β ≫ j)⟦m⟧'
  exact Eq.trans (congrArg (fun k : ShiftedHom (QD.obj La) (QD.obj Lb) m => (α ≫ i) ≫ k) hd)
    (Eq.trans hLeft (Eq.trans hMiddle (Eq.trans hRight
      (congrArg (fun k : ShiftedHom ((QC ⋙ FH).obj Ka) ((QC ⋙ FH).obj Kb) m =>
        k ≫ (β ≫ j)⟦m⟧') hSource.symm))))

end CategoryTheory.Functor
