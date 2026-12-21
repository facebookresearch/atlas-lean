/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowsEndpointHomology
public import MathlibExt.Algebra.Homology.ShortComplex.OppositeHomologyDataComparison
public import MathlibExt.Algebra.Homology.LowestDegreeLeftExactHomology

/-!
# The actual split-row chart at the lowest retained cochain degree

The unop of the constructed truncated row has its earned strict lower
bound. Its native zero-outgoing endpoint homology data dualize to chosen
kernel data in that cochain degree. Mapping those data uses precisely the
finite-limit hypotheses of the existing lowest-degree comparison.

The original row has no strict lower-bound hypothesis. Its supplied split
homology comparison is retained, including the native homology-unop factor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex₂

namespace HomologicalComplex.SplitCycleRows

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {K : ChainComplex Cᵒᵖ ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e) (n : ℤ)

/-- The actual truncated cochain short complex has zero incoming differential. -/
lemma goodTrunc_unop_sc_f_eq_zero : ((rowGoodTruncGE K n).unop.sc n).f = 0 := by
  let T := (rowGoodTruncGE K n).unop
  change T.d ((ComplexShape.up ℤ).prev n) n = 0
  have hp : (ComplexShape.up ℤ).prev n < n := by rw [CochainComplex.prev]; omega
  exact (T.isZero_of_isStrictlyGE n _ hp).eq_of_src _ _

/-- Native unop endpoint data identify actual cochain homology with retained structural homology. -/
def goodTruncUnopStructuralHomologyIso :
    (rowGoodTruncGE K n).unop.homology n ≅ ((R.goodTruncGE n).H n).unop :=
  ((R.goodTruncGE n).endpointHomologyData n).unop.left.homologyIso

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The actual truncated endpoint homology data are preserved under the genuine
lowest-degree context. -/
def goodTruncMappedUnopHomologyData :
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (rowGoodTruncGE K n).unop).sc n).HomologyData := by
  let T := (rowGoodTruncGE K n).unop
  letI : F.PreservesLeftHomologyOf (T.sc n) :=
    F.preservesLeftHomology_of_strict_cochain_bound T n
  letI : F.PreservesRightHomologyOf (T.sc n) :=
    F.preservesRightHomology_of_zero_f (T.sc n) (R.goodTrunc_unop_sc_f_eq_zero n)
  exact ((R.goodTruncGE n).endpointHomologyData n).unop.map F

/-- The mapped full data have the actual mapped endpoint projection in their opposite right part. -/
lemma goodTruncMappedUnopHomologyData_op_p :
    (R.goodTruncMappedUnopHomologyData n F).op.right.p =
      F.op.map ((R.goodTruncGE n).endpointHomologyProjection n) := by
  change (F.map (((R.goodTruncGE n).endpointHomologyProjection n).unop)).op = _
  rfl

/-- The mapped full data retain the identity homology inclusion at the endpoint. -/
lemma goodTruncMappedUnopHomologyData_op_ι :
    (R.goodTruncMappedUnopHomologyData n F).op.right.ι = 𝟙 _ := by
  change (F.map (𝟙 (((R.goodTruncGE n).H n).unop))).op = 𝟙 _
  rw [F.map_id, op_id]

/-- The actual existing mapped split chart equals the mapped opposite endpoint data chart. -/
lemma goodTrunc_mapHomologyIso_eq_mappedUnopData :
    (R.goodTruncGE n).mapHomologyIso F.op n =
      (R.goodTruncMappedUnopHomologyData n F).op.right.homologyIso := by
  apply Iso.ext
  let S := R.goodTruncGE n
  let M := (F.op.mapHomologicalComplex (ComplexShape.down ℤ)).obj (rowGoodTruncGE K n)
  let h := (R.goodTruncMappedUnopHomologyData n F).op.right
  have hι : h.homologyIso.hom = (M.sc n).homologyι ≫ h.opcyclesIso.hom := by
    have hc := h.homologyIso_hom_comp_ι
    rw [R.goodTruncMappedUnopHomologyData_op_ι] at hc
    simpa only [Category.comp_id] using hc
  apply (cancel_epi (S.mappedCycleLift F.op n ≫ M.homologyπ n)).1
  rw [S.mappedCycleLift_π_mapHomologyIso]
  symm
  calc
    (S.mappedCycleLift F.op n ≫ M.homologyπ n) ≫ h.homologyIso.hom =
        S.mappedCycleLift F.op n ≫ M.iCycles n ≫ h.p := by
      rw [hι]
      simp only [Category.assoc]
      rw [← Category.assoc (M.homologyπ n) (M.homologyι n) h.opcyclesIso.hom,
        HomologicalComplex.homology_π_ι, Category.assoc,
        h.pOpcycles_comp_opcyclesIso_hom]
    _ = F.op.map (S.z n) ≫ F.op.map (S.endpointHomologyProjection n) := by
      rw [← Category.assoc, S.mappedCycleLift_i,
        R.goodTruncMappedUnopHomologyData_op_p]
    _ = F.op.map (S.p n) := by
      rw [← F.op.map_comp, S.z_endpointHomologyProjection]

/-- The actual existing mapped split chart, with its native unop homology factor. -/
def goodTruncMappedUnopHomologyIso :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (rowGoodTruncGE K n).unop).homology n ≅
      F.obj (((R.goodTruncGE n).H n).unop) :=
  HomologicalComplex.homologyUnop
      ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).obj (rowGoodTruncGE K n)) n ≪≫
    ((R.goodTruncGE n).mapHomologyIso F.op n).symm.unop

/-- The native opposite-data comparison computes the actual mapped split chart. -/
lemma goodTruncMappedUnopHomologyIso_eq_data :
    R.goodTruncMappedUnopHomologyIso n F =
      (R.goodTruncMappedUnopHomologyData n F).left.homologyIso := by
  rw [goodTruncMappedUnopHomologyIso,
    R.goodTrunc_mapHomologyIso_eq_mappedUnopData]
  exact (R.goodTruncMappedUnopHomologyData n F).op_unop_left_homologyIso.symm

/-- The actual mapped split chart equals the canonical lowest-degree chart and source
homology factor. -/
lemma goodTruncMappedUnopHomologyIso_eq_lowestDegree :
    R.goodTruncMappedUnopHomologyIso n F =
      F.lowestDegreeHomologyIso (rowGoodTruncGE K n).unop n ≪≫
        F.mapIso (R.goodTruncUnopStructuralHomologyIso n) := by
  let T := (rowGoodTruncGE K n).unop
  let h := ((R.goodTruncGE n).endpointHomologyData n).unop.left
  letI : F.PreservesLeftHomologyOf (T.sc n) :=
    F.preservesLeftHomology_of_strict_cochain_bound T n
  rw [R.goodTruncMappedUnopHomologyIso_eq_data]
  change (h.map F).homologyIso = (T.sc n).mapHomologyIso F ≪≫ F.mapIso h.homologyIso
  rw [h.mapHomologyIso_eq]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

/-- The source endpoint chart retains the original supplied homology object at the cut. -/
def goodTruncUnopOriginalHomologyIso :
    (rowGoodTruncGE K n).unop.homology n ≅ (R.H n).unop :=
  R.goodTruncUnopStructuralHomologyIso n ≪≫
    (R.goodTruncHomologyIso n n (le_refl n)).symm.unop

/-- The normalized mapped chart targets F of the actual original supplied homology object. -/
def goodTruncMappedUnopOriginalHomologyIso :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (rowGoodTruncGE K n).unop).homology n ≅ F.obj (R.H n).unop :=
  R.goodTruncMappedUnopHomologyIso n F ≪≫
    F.mapIso (R.goodTruncHomologyIso n n (le_refl n)).symm.unop

/-- The original-H normalization uses the actual lowest-degree comparison on the truncated row. -/
lemma goodTruncMappedUnopOriginalHomologyIso_eq_lowestDegree :
    R.goodTruncMappedUnopOriginalHomologyIso n F =
      F.lowestDegreeHomologyIso (rowGoodTruncGE K n).unop n ≪≫
        F.mapIso (R.goodTruncUnopOriginalHomologyIso n) := by
  rw [goodTruncMappedUnopOriginalHomologyIso,
    R.goodTruncMappedUnopHomologyIso_eq_lowestDegree, goodTruncUnopOriginalHomologyIso,
    Functor.mapIso_trans, Iso.trans_assoc]

end HomologicalComplex.SplitCycleRows
