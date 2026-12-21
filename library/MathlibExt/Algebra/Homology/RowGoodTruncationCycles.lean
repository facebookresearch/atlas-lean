/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.RowGoodTruncationHomology
public import MathlibExt.Algebra.Homology.SplitCycleRowsNativeCycles

/-!
# Original-term and cycle charts of the existing row truncation

The actual native row functor is retained. Its inclusion is an isomorphism
above the cut and is the native cycle inclusion at the cut. These two
characteristics, together with the zero terms below the cut, are sufficient
to transport both supplied split rows without replacing the original row.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : ChainComplex Cᵒᵖ ℤ) (n : ℤ)

/-- The object of the existing native opposite-row good truncation. -/
abbrev rowGoodTruncGE : ChainComplex Cᵒᵖ ℤ :=
  (rowGoodTruncGEFunctor (C := C) n).obj K

/-- The actual natural inclusion of the native truncated row. -/
abbrev rowGoodTruncGEι : rowGoodTruncGE K n ⟶ K :=
  (rowGoodTruncGEInclusion (C := C) n).app K

/-- The unop of the actual row object is its native cochain good truncation. -/
lemma rowGoodTruncGE_unop : (rowGoodTruncGE K n).unop = K.unop.truncGE n := rfl

/-- The actual row truncation has zero original terms below its cut. -/
lemma rowGoodTruncGE_isZero (i : ℤ) (hi : i < n) :
    IsZero ((rowGoodTruncGE K n).X i) :=
  ((K.unop.truncGE n).isZero_of_isStrictlyGE n i hi).op

/-- Every component of the actual row inclusion is monic. -/
instance rowGoodTruncGEι_f_mono (i : ℤ) : Mono ((rowGoodTruncGEι K n).f i) := by
  change Mono ((K.unop.πTruncGE n).f i).op
  infer_instance

/-- The native cochain projection uses its original-term chart above the cut. -/
lemma rowGoodTruncGEπ_f_above (i : ℤ) (hi : n < i) :
    (K.unop.πTruncGE n).f i = (K.unop.truncGEXIso n i hi).inv := by
  let E := ComplexShape.embeddingUpIntGE n
  let j : ℕ := (i - n).natAbs
  have hj : E.f j = i := by
    dsimp only [E, j, ComplexShape.embeddingUpIntGE_f]
    rw [Int.natAbs_of_nonneg (by omega)]
    omega
  have hb : ¬ E.BoundaryGE j := by
    rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]
    dsimp only [j]
    rw [Int.natAbs_eq_zero]
    omega
  change (HomologicalComplex.πTruncGE K.unop E).f i = _
  rw [HomologicalComplex.πTruncGE, E.liftExtend_f _ _ hj,
    K.unop.restrictionToTruncGE'_f_eq_iso_hom_iso_inv E hj hb]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  simp only [Category.assoc]
  rfl

/-- The actual opposite-row inclusion is its native original-term isomorphism above the cut. -/
def rowGoodTruncGEAboveIso (i : ℤ) (hi : n < i) :
    (rowGoodTruncGE K n).X i ≅ K.X i :=
  (K.unop.truncGEXIso n i hi).symm.op

/-- The above-cut chart is the actual component of the row inclusion. -/
@[reassoc (attr := simp)]
lemma rowGoodTruncGEAboveIso_hom (i : ℤ) (hi : n < i) :
    (rowGoodTruncGEAboveIso K n i hi).hom = (rowGoodTruncGEι K n).f i := by
  change (K.unop.truncGEXIso n i hi).inv.op = ((K.unop.πTruncGE n).f i).op
  rw [rowGoodTruncGEπ_f_above]

/-- The native cochain projection uses its actual opcycles quotient at the cut. -/
lemma rowGoodTruncGEπ_f_at :
    (K.unop.πTruncGE n).f n =
      K.unop.pOpcycles n ≫ (K.unop.truncGEXIsoOpcycles n).inv := by
  let E := ComplexShape.embeddingUpIntGE n
  have h₀ : E.f 0 = n := by simp [E]
  have hb : E.BoundaryGE 0 := by
    rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]
  change (HomologicalComplex.πTruncGE K.unop E).f n = _
  rw [HomologicalComplex.πTruncGE, E.liftExtend_f _ _ h₀,
    K.unop.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv E h₀ hb]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  simp only [Category.assoc]
  rfl

/-- At the cut the actual opposite-row object identifies with the original native cycles. -/
def rowGoodTruncGECyclesIso : (rowGoodTruncGE K n).X n ≅ K.cycles n :=
  (K.unop.truncGEXIsoOpcycles n).symm.op ≪≫ (K.unop.cyclesOpIso n).symm

/-- The endpoint chart followed by the original cycle inclusion is the actual row inclusion. -/
@[reassoc (attr := simp)]
lemma rowGoodTruncGECyclesIso_hom_iCycles :
    (rowGoodTruncGECyclesIso K n).hom ≫ K.iCycles n = (rowGoodTruncGEι K n).f n := by
  dsimp only [rowGoodTruncGECyclesIso, Iso.trans_hom, Iso.symm_hom, Iso.op_hom]
  rw [Category.assoc]
  have hc : (K.unop.cyclesOpIso n).inv ≫ K.iCycles n = (K.unop.pOpcycles n).op :=
    ShortComplex.cyclesOpIso_inv_op_iCycles (K.unop.sc n)
  rw [hc]
  change _ = ((K.unop.πTruncGE n).f n).op
  rw [rowGoodTruncGEπ_f_at, op_comp]

/-- The actual truncated differential is zero at the lower endpoint. -/
lemma rowGoodTruncGE_d_at (i : ℤ) (hi : i < n) :
    (rowGoodTruncGE K n).d n i = 0 :=
  (rowGoodTruncGE_isZero K n i hi).eq_of_tgt _ _

/-- The original inclusion commutes with every native truncated differential. -/
@[reassoc]
lemma rowGoodTruncGE_d_ι (i j : ℤ) :
    (rowGoodTruncGE K n).d i j ≫ (rowGoodTruncGEι K n).f j =
      (rowGoodTruncGEι K n).f i ≫ K.d i j :=
  (rowGoodTruncGEι K n).comm i j

end HomologicalComplex₂
