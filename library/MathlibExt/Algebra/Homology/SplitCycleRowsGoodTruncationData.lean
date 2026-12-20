/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.RowGoodTruncationCycles

/-!
# The supplied boundary, cycle and homology data after good truncation

The three structural families are the original families in degrees at
least the cut and are zero below it. The complex itself is the existing
native row truncation. At the cut its term is identified with the supplied
cycles object; above the cut the original term chart is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex₂

namespace HomologicalComplex.SplitCycleRows

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

open scoped Classical in
/-- Retain a structural family at and above a cut and put zero below it. -/
def retainedFamily (A : ℤ → Cᵒᵖ) (n i : ℤ) : Cᵒᵖ :=
  if n ≤ i then A i else 0

/-- A retained structural object is the original object in its original degree. -/
def retainedFamilyIso (A : ℤ → Cᵒᵖ) (n i : ℤ) (hi : n ≤ i) :
    retainedFamily A n i ≅ A i :=
  eqToIso (if_pos hi)

/-- A structural object below the cut is zero. -/
lemma retainedFamily_isZero (A : ℤ → Cᵒᵖ) (n i : ℤ) (hi : i < n) :
    IsZero (retainedFamily A n i) := by
  dsimp only [retainedFamily]
  rw [if_neg (by omega)]
  exact isZero_zero _

open scoped Classical in
/-- The actual inclusion of a retained structural family into the original family. -/
def retainedFamilyι (A : ℤ → Cᵒᵖ) (n i : ℤ) : retainedFamily A n i ⟶ A i :=
  if hi : n ≤ i then (retainedFamilyIso A n i hi).hom else 0

/-- The structural family inclusion is its original-object chart in a retained degree. -/
@[simp]
lemma retainedFamilyι_of_le (A : ℤ → Cᵒᵖ) (n i : ℤ) (hi : n ≤ i) :
    retainedFamilyι A n i = (retainedFamilyIso A n i hi).hom := by
  dsimp only [retainedFamilyι]
  rw [dif_pos hi]

open scoped Classical in
/-- A structural row morphism is retained between the same cut families. -/
def retainedFamilyMap {A B : ℤ → Cᵒᵖ} (f : ∀ i, A i ⟶ B i) (n i : ℤ) :
    retainedFamily A n i ⟶ retainedFamily B n i :=
  if hi : n ≤ i then
    (retainedFamilyIso A n i hi).hom ≫ f i ≫ (retainedFamilyIso B n i hi).inv
  else 0

/-- The retained row morphism has its original structural inclusion square. -/
@[reassoc]
lemma retainedFamilyMap_ι {A B : ℤ → Cᵒᵖ} (f : ∀ i, A i ⟶ B i) (n i : ℤ) :
    retainedFamilyMap f n i ≫ retainedFamilyι B n i = retainedFamilyι A n i ≫ f i := by
  classical
  by_cases hi : n ≤ i
  · simp only [retainedFamilyMap, retainedFamilyι, dif_pos hi, Category.assoc,
      Iso.inv_hom_id_assoc]
  · simp only [retainedFamilyMap, retainedFamilyι, dif_neg hi,
      Limits.zero_comp, Limits.zero_comp]

variable {K : ChainComplex Cᵒᵖ ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e) (n : ℤ)

/-- The boundary family of the native good-truncated split row. -/
abbrev goodTruncB (i : ℤ) : Cᵒᵖ := retainedFamily R.B n i

/-- The cycle family of the native good-truncated split row. -/
abbrev goodTruncZ (i : ℤ) : Cᵒᵖ := retainedFamily R.Z n i

/-- The homology family of the native good-truncated split row. -/
abbrev goodTruncH (i : ℤ) : Cᵒᵖ := retainedFamily R.H n i

/-- The original first-row boundary inclusion is retained in the cut families. -/
abbrev goodTrunc_b (i : ℤ) : R.goodTruncB n i ⟶ R.goodTruncZ n i :=
  retainedFamilyMap R.b n i

/-- The original first-row homology quotient is retained in the cut families. -/
abbrev goodTrunc_p (i : ℤ) : R.goodTruncZ n i ⟶ R.goodTruncH n i :=
  retainedFamilyMap R.p n i

/-- The endpoint native term is the supplied structural cycles object. -/
def goodTruncAtIso : (rowGoodTruncGE K n).X n ≅ R.Z n :=
  rowGoodTruncGECyclesIso K n ≪≫ (R.nativeCyclesIso n).symm

/-- The endpoint term chart retains the original supplied cycle inclusion. -/
@[reassoc (attr := simp)]
lemma goodTruncAtIso_hom_z :
    (R.goodTruncAtIso n).hom ≫ R.z n = (rowGoodTruncGEι K n).f n := by
  dsimp only [goodTruncAtIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, R.nativeCyclesIso_inv_z,
    rowGoodTruncGECyclesIso_hom_iCycles]

open scoped Classical in
/-- Structural cycles include into the actual native truncated terms. -/
def goodTrunc_z (i : ℤ) : R.goodTruncZ n i ⟶ (rowGoodTruncGE K n).X i :=
  if hi : n < i then
    (retainedFamilyIso R.Z n i (by omega)).hom ≫ R.z i ≫
      (rowGoodTruncGEAboveIso K n i hi).inv
  else if hni : i = n then
    (retainedFamilyIso R.Z n i (by omega)).hom ≫
      eqToHom (congrArg R.Z hni) ≫ (R.goodTruncAtIso n).inv ≫
        eqToHom (congrArg (rowGoodTruncGE K n).X hni.symm)
  else 0

open scoped Classical in
/-- The original term-to-boundaries map is retained above the cut and is zero at the cut. -/
def goodTrunc_d (i : ℤ) : (rowGoodTruncGE K n).X i ⟶ R.goodTruncB n (e i) :=
  if hi : n < i then
    (rowGoodTruncGEAboveIso K n i hi).hom ≫ R.d i ≫
      (retainedFamilyIso R.B n (e i) (by rw [R.downEquiv_apply]; omega)).inv
  else 0

/-- At the cut the structural cycles inclusion is the inverse actual endpoint chart. -/
lemma goodTrunc_z_at : R.goodTrunc_z n n =
    (retainedFamilyIso R.Z n n (le_refl n)).hom ≫ (R.goodTruncAtIso n).inv := by
  classical
  simp only [goodTrunc_z, dif_neg (lt_irrefl n), dif_pos rfl,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- At the cut the actual endpoint chart recovers the original structural cycles object. -/
@[reassoc]
lemma goodTrunc_z_at_chart :
    R.goodTrunc_z n n ≫ (R.goodTruncAtIso n).hom =
      (retainedFamilyIso R.Z n n (le_refl n)).hom := by
  rw [R.goodTrunc_z_at, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The retained first-row maps form an actual short complex. -/
lemma goodTrunc_bp (i : ℤ) : R.goodTrunc_b n i ≫ R.goodTrunc_p n i = 0 := by
  classical
  by_cases hi : n ≤ i
  · simp only [goodTrunc_b, goodTrunc_p, retainedFamilyMap, dif_pos hi,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (R.b i) (R.p i) (retainedFamilyIso R.H n i hi).inv,
      R.bp, Limits.zero_comp, Limits.comp_zero]
  · simp only [goodTrunc_b, goodTrunc_p, retainedFamilyMap, dif_neg hi, Limits.zero_comp]

/-- The retained structural cycles have the actual original-row inclusion square. -/
@[reassoc]
lemma goodTrunc_z_ι (i : ℤ) :
    R.goodTrunc_z n i ≫ (rowGoodTruncGEι K n).f i = retainedFamilyι R.Z n i ≫ R.z i := by
  classical
  obtain hi | rfl | hi := lt_trichotomy i n
  · simp only [goodTrunc_z, dif_neg (by omega), dif_neg (by omega),
      retainedFamilyι, dif_neg (by omega), Limits.zero_comp]
  · simp only [goodTrunc_z, dif_neg (lt_irrefl n), dif_pos rfl, eqToHom_refl,
      Category.id_comp, Category.comp_id, retainedFamilyι, dif_pos (le_refl n)]
    rw [Category.assoc, ← R.goodTruncAtIso_hom_z, Iso.inv_hom_id_assoc]
  · simp only [goodTrunc_z, dif_pos hi, retainedFamilyι, dif_pos (by omega)]
    rw [← rowGoodTruncGEAboveIso_hom K n i hi]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The retained structural cycles are killed by the actual term-to-boundaries map. -/
lemma goodTrunc_zd (i : ℤ) : R.goodTrunc_z n i ≫ R.goodTrunc_d n i = 0 := by
  classical
  by_cases hi : n < i
  · simp only [goodTrunc_z, goodTrunc_d, dif_pos hi,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (R.z i) (R.d i)
        (retainedFamilyIso R.B n (e i) (by rw [R.downEquiv_apply]; omega)).inv,
      R.zd, Limits.zero_comp, Limits.comp_zero]
  · simp only [goodTrunc_d, dif_neg hi, Limits.comp_zero]

/-- The truncated differential has the original structural factorization. -/
lemma goodTrunc_differential_eq (i : ℤ) :
    (rowGoodTruncGE K n).d i (e i) =
      R.goodTrunc_d n i ≫ R.goodTrunc_b n (e i) ≫ R.goodTrunc_z n (e i) := by
  classical
  by_cases hi : n < i
  · have he : n ≤ e i := by rw [R.downEquiv_apply]; omega
    apply (cancel_mono ((rowGoodTruncGEι K n).f (e i))).1
    rw [rowGoodTruncGE_d_ι]
    simp only [Category.assoc, R.goodTrunc_z_ι, goodTrunc_d, dif_pos hi,
      goodTrunc_b, retainedFamilyMap, dif_pos he,
      retainedFamilyι, dif_pos he, Iso.inv_hom_id_assoc]
    rw [← rowGoodTruncGEAboveIso_hom K n i hi, R.differential_eq]
    simp only [Category.assoc]
  · have he : e i < n := by rw [R.downEquiv_apply]; omega
    rw [(rowGoodTruncGE_isZero K n (e i) he).eq_of_tgt
      ((rowGoodTruncGE K n).d i (e i)) 0]
    simp only [goodTrunc_d, dif_neg hi, Limits.zero_comp]

end HomologicalComplex.SplitCycleRows
