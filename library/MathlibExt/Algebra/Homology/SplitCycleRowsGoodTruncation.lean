/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowsGoodTruncationData

/-!
# Transporting the actual supplied split rows through native good truncation

The original first splitting is retained in every degree at least the cut.
The second splitting is transported through the original-term chart above
the cut. At the cut it is the canonical identity/zero splitting of the
actual cycles term. Below the cut both short rows are zero rows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex₂

namespace HomologicalComplex.SplitCycleRows

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K : ChainComplex Cᵒᵖ ℤ} {e : ℤ ≃ ℤ} (R : SplitCycleRows K e) (n : ℤ)

/-- The actual first short row of the good-truncated structural families. -/
abbrev goodTruncFirstRow (i : ℤ) : ShortComplex Cᵒᵖ :=
  ShortComplex.mk (R.goodTrunc_b n i) (R.goodTrunc_p n i) (R.goodTrunc_bp n i)

/-- The actual second short row in the native good-truncated complex. -/
abbrev goodTruncSecondRow (i : ℤ) : ShortComplex Cᵒᵖ :=
  ShortComplex.mk (R.goodTrunc_z n i) (R.goodTrunc_d n i) (R.goodTrunc_zd n i)

/-- Above and at the cut the first short row is the supplied original short row. -/
def goodTruncFirstRowIso (i : ℤ) (hi : n ≤ i) :
    ShortComplex.mk (R.b i) (R.p i) (R.bp i) ≅ R.goodTruncFirstRow n i :=
  ShortComplex.isoMk (retainedFamilyIso R.B n i hi).symm
    (retainedFamilyIso R.Z n i hi).symm (retainedFamilyIso R.H n i hi).symm
    (by simp [goodTruncFirstRow, goodTrunc_b, retainedFamilyMap, hi, Category.assoc])
    (by simp [goodTruncFirstRow, goodTrunc_p, retainedFamilyMap, hi, Category.assoc])

/-- Above the cut the second short row is the supplied original short row. -/
def goodTruncSecondRowIso (i : ℤ) (hi : n < i) :
    ShortComplex.mk (R.z i) (R.d i) (R.zd i) ≅ R.goodTruncSecondRow n i :=
  ShortComplex.isoMk (retainedFamilyIso R.Z n i (by omega)).symm
    (rowGoodTruncGEAboveIso K n i hi).symm
    (retainedFamilyIso R.B n (e i) (by rw [R.downEquiv_apply]; omega)).symm
    (by simp [goodTruncSecondRow, goodTrunc_z, hi, Category.assoc])
    (by simp [goodTruncSecondRow, goodTrunc_d, hi, Category.assoc])

/-- The first splitting is the transported original splitting in retained degrees. -/
def goodTruncFirstSplitting (i : ℤ) : (R.goodTruncFirstRow n i).Splitting := by
  classical
  by_cases hi : n ≤ i
  · exact (R.splitting₁ i).ofIso (R.goodTruncFirstRowIso n i hi)
  · exact ShortComplex.Splitting.ofIsZero _
      (retainedFamily_isZero R.B n i (by omega))
      (retainedFamily_isZero R.Z n i (by omega))
      (retainedFamily_isZero R.H n i (by omega))

/-- At the cut the structural cycles include by an actual isomorphism. -/
instance goodTrunc_z_at_isIso : IsIso (R.goodTrunc_z n n) := by
  change IsIso (R.goodTrunc_z n n)
  simp only [goodTrunc_z, dif_neg (lt_irrefl n), dif_pos rfl,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  infer_instance

/-- The second row has zero boundary target at the cut. -/
lemma goodTrunc_B_next_at_isZero : IsZero (R.goodTruncB n (e n)) :=
  retainedFamily_isZero R.B n (e n) (by rw [R.downEquiv_apply]; omega)

/-- The endpoint second splitting is the native identity/zero splitting. -/
def goodTruncSecondSplittingAt : (R.goodTruncSecondRow n n).Splitting :=
  ShortComplex.Splitting.ofIsIsoOfIsZero _ (by infer_instance)
    (R.goodTrunc_B_next_at_isZero n)

/-- The endpoint second splitting has the actual inverse cycles inclusion as retraction. -/
lemma goodTruncSecondSplittingAt_r :
    (R.goodTruncSecondSplittingAt n).r = inv (R.goodTrunc_z n n) := rfl

/-- The endpoint second splitting has zero boundary section. -/
@[simp]
lemma goodTruncSecondSplittingAt_s : (R.goodTruncSecondSplittingAt n).s = 0 := rfl

/-- Both original second-row splittings are transported, with a canonical endpoint row. -/
def goodTruncSecondSplitting (i : ℤ) : (R.goodTruncSecondRow n i).Splitting := by
  classical
  by_cases hi : i < n
  · exact ShortComplex.Splitting.ofIsZero _
      (retainedFamily_isZero R.Z n i hi)
      (rowGoodTruncGE_isZero K n i hi)
      (retainedFamily_isZero R.B n (e i) (by rw [R.downEquiv_apply]; omega))
  · by_cases hni : i = n
    · subst i
      exact R.goodTruncSecondSplittingAt n
    · exact (R.splitting₂ i).ofIso (R.goodTruncSecondRowIso n i (by omega))

/-- The supplied split rows transport to the existing native good-truncated row. -/
def goodTruncGE : SplitCycleRows (rowGoodTruncGE K n) e where
  B := R.goodTruncB n
  Z := R.goodTruncZ n
  H := R.goodTruncH n
  b := R.goodTrunc_b n
  p := R.goodTrunc_p n
  z := R.goodTrunc_z n
  d := R.goodTrunc_d n
  bp := R.goodTrunc_bp n
  zd := R.goodTrunc_zd n
  splitting₁ := R.goodTruncFirstSplitting n
  splitting₂ := R.goodTruncSecondSplitting n
  differential_eq := R.goodTrunc_differential_eq n
  rel_iff := R.rel_iff

/-- The constructed splitting retains the actual supplied first splitting at the cut. -/
lemma goodTruncGE_splitting₁_at :
    (R.goodTruncGE n).splitting₁ n =
      (R.splitting₁ n).ofIso (R.goodTruncFirstRowIso n n (le_refl n)) := by
  dsimp only [goodTruncGE, goodTruncFirstSplitting]
  rw [dif_pos (le_refl n)]

/-- The constructed splitting uses the canonical identity/zero second row at the cut. -/
lemma goodTruncGE_splitting₂_at :
    (R.goodTruncGE n).splitting₂ n = R.goodTruncSecondSplittingAt n := by
  dsimp only [goodTruncGE, goodTruncSecondSplitting]
  simp only [lt_irrefl, dite_false, dite_true]

/-- Below the cut the constructed boundary objects are zero. -/
lemma goodTruncGE_B_isZero (i : ℤ) (hi : i < n) : IsZero ((R.goodTruncGE n).B i) :=
  retainedFamily_isZero R.B n i hi

/-- Below the cut the constructed cycles objects are zero. -/
lemma goodTruncGE_Z_isZero (i : ℤ) (hi : i < n) : IsZero ((R.goodTruncGE n).Z i) :=
  retainedFamily_isZero R.Z n i hi

/-- Below the cut the constructed homology objects are zero. -/
lemma goodTruncGE_H_isZero (i : ℤ) (hi : i < n) : IsZero ((R.goodTruncGE n).H i) :=
  retainedFamily_isZero R.H n i hi

/-- The unop of the actual native truncated row has its earned strict cochain bound. -/
instance goodTruncGE_unop_isStrictlyGE : (rowGoodTruncGE K n).unop.IsStrictlyGE n := by
  change (K.unop.truncGE n).IsStrictlyGE n
  infer_instance

end HomologicalComplex.SplitCycleRows
