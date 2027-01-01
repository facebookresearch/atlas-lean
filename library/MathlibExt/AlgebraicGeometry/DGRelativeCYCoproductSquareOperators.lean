/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
public import MathlibExt.CategoryTheory.DGModuleConeShiftModelsShiftMap
public import MathlibExt.CategoryTheory.DGInductionOfShift
public import MathlibExt.CategoryTheory.DGSplitInductionMate
public import MathlibExt.CategoryTheory.DGSplitConeLeg
public import MathlibExt.CategoryTheory.DGSplitProjectionDual

/-!
# The four arrows of the relative Calabi–Yau coproduct square

Use induction of each shifted bar as the target shift. The unit at this
source has identity mate, so the fibre equations hold strictly. The second
summand enters with a negative sign on both the dual and fibre sides.
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.CategoryTheory.DGCoherentIndexModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels

universe u

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2400000 in
-- Both normalized units and both fibre equations depend on the chosen target shifts.
/-- The four coproduct-square arrows are normalized by native shifts and signed cone blocks. -/
@[nolint defsWithUnderscore]
def relative_cy_coproduct_square_operators (k : Type u) [Field k] (A B X : DGCat k)
    (S : NegativeTraceSystem k) (P : DGCoproductModel A B) (f : A ⟶ X) (g : B ⟶ X)
    (U : CoproductFunctorModel P f g) (DA : CYCategoryData S A) (DB : CYCategoryData S B)
    (DP : CYCategoryData S P.category) (DX : CYCategoryData S X)
    (E : RelativeCYContext S f DA DX) (F : RelativeCYContext S g DB DX)
    (EF : RelativeCYContext S U.functor DP DX) (K : CoproductSplitContext P f g U DA DB DP DX E F EF)
    (n : ℤ) (C : RelativeConeContext EF n)
    (SA : CofibrantShiftModel (⟨DA.bar.module, DA.bar.cofibrant⟩) (1 - n))
    (SB : CofibrantShiftModel (⟨DB.bar.module, DB.bar.cofibrant⟩) (1 - n)) :
  CoproductSquareOperators K n C SA SB := by
  apply Classical.choice
  obtain ⟨⟨dA⟩, ⟨dB⟩⟩ := MathlibExt.CategoryTheory.DGSplitProjectionDual.exists_dual_projections K
  obtain ⟨a, ha, eA, heA, actA⟩ :=
    MathlibExt.CategoryTheory.DGInductionOfShift.exists_induced E.induction.functor SA
  obtain ⟨b, hb, eB, heB, actB⟩ :=
    MathlibExt.CategoryTheory.DGInductionOfShift.exists_induced F.induction.functor SB
  let MA : DGDerivedModules k (enveloping A A) := ⟨SA.module, SA.cofibrant⟩
  let MB : DGDerivedModules k (enveloping B B) := ⟨SB.module, SB.cofibrant⟩
  let TA : CofibrantShiftModel (E.induction.functor.obj ⟨DA.bar.module, DA.bar.cofibrant⟩)
      (1 - n) :=
    { module := (E.induction.functor.obj MA).obj
      valueIso := eA
      action_eq := actA
      cofibrant := (E.induction.functor.obj MA).property }
  let TB : CofibrantShiftModel (F.induction.functor.obj ⟨DB.bar.module, DB.bar.cofibrant⟩)
      (1 - n) :=
    { module := (F.induction.functor.obj MB).obj
      valueIso := eB
      action_eq := actB
      cofibrant := (F.induction.functor.obj MB).property }
  obtain ⟨lA, hlA⟩ := MathlibExt.CategoryTheory.DGSplitConeLeg.exists_leg
    C.coneCounit.toModuleConeModel K.projectionA C.leftShift.toModuleShiftModel
    TA.toModuleShiftModel
  obtain ⟨lB, hlB⟩ := MathlibExt.CategoryTheory.DGSplitConeLeg.exists_leg
    C.coneCounit.toModuleConeModel K.projectionB C.leftShift.toModuleShiftModel
    TB.toModuleShiftModel
  let equiv (M : RightModule k (enveloping X X)) : ModuleHomotopyEquivalence (𝟙 M) :=
    { inverse := 𝟙 _
      left := 0
      right := 0
      left_eq := by
        rw [Category.comp_id, moduleCycle, DGFunctor.homEquivDGCycles_id, sub_self]
        exact map_zero (dgDifferential k (-1) (X := M) (Y := M))
      right_eq := by
        rw [Category.comp_id, moduleCycle, DGFunctor.homEquivDGCycles_id, sub_self]
        exact map_zero (dgDifferential k (-1) (X := M) (Y := M)) }
  refine ⟨{
    dualProjectionA := dA
    dualProjectionB := dB
    targetShiftA := TA
    targetShiftB := TB
    shiftUnitA := ⟨(DGFunctor.homEquivDGCycles k _ _).symm
      ⟨E.induction.unit MA, (mem_dgCycles k).mpr (E.induction.unit_closed MA)⟩, ?_⟩
    shiftUnitB := ⟨(DGFunctor.homEquivDGCycles k _ _).symm
      ⟨F.induction.unit MB, (mem_dgCycles k).mpr (F.induction.unit_closed MB)⟩, ?_⟩
    shiftA := ⟨𝟙 _, ?_, equiv _⟩
    shiftB := ⟨𝟙 _, ?_, equiv _⟩
    counitShiftA :=
      WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted.dg_diagram_module_shift_map
        k _ _ _ E.counit.map _ TA.toModuleShiftModel C.rightShift.toModuleShiftModel
    counitShiftB :=
      WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted.dg_diagram_module_shift_map
        k _ _ _ F.counit.map _ TB.toModuleShiftModel C.rightShift.toModuleShiftModel
    fibreA := lA
    fibreB := negatedModuleMap lB
    fibreA_eq := ?_
    fibreB_eq := ?_ }⟩
  · intro x y r
    have h := MathlibExt.CategoryTheory.DGSplitInductionMate.unit_component E.induction a x y r
    rw [ha, ← heA, Category.assoc] at h
    rw [moduleComponent_f, DGNatTrans.dgApp_eq_dgClosedHom,
      ← DGFunctor.dgApp_homEquivDGCycles_apply, Equiv.apply_symm_apply]
    exact h
  · intro x y r
    have h := MathlibExt.CategoryTheory.DGSplitInductionMate.unit_component F.induction b x y r
    rw [hb, ← heB, Category.assoc] at h
    rw [moduleComponent_f, DGNatTrans.dgApp_eq_dgClosedHom,
      ← DGFunctor.dgApp_homEquivDGCycles_apply, Equiv.apply_symm_apply]
    exact h
  · refine (MathlibExt.CategoryTheory.DGSplitInductionMate.identity_mate E.induction MA).trans ?_
    simp [moduleCycle]
  · refine (MathlibExt.CategoryTheory.DGSplitInductionMate.identity_mate F.induction MB).trans ?_
    simp [moduleCycle]
  · intro x y r
    rw [Category.comp_id]
    exact hlA (moduleIndex X X x y) r
  · intro x y r
    have neg : (moduleComponent (negatedModuleMap lB) (moduleIndex X X x y)).f r =
        -(moduleComponent lB (moduleIndex X X x y)).f r := by
      simp only [moduleComponent_f, DGNatTrans.dgApp_eq_dgClosedHom,
        ← DGFunctor.dgApp_homEquivDGCycles_apply, negatedModuleMap, Equiv.apply_symm_apply,
        Submodule.coe_neg, map_neg]
      exact CochainComplex.HomComplex.Cochain.neg_v _ _ _ _
    rw [Category.comp_id, neg, Preadditive.neg_comp, hlB]

end WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted
