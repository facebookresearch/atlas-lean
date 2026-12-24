/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.FirstQuadrantGradedPieceCokernelMap

/-!
# Degreewise splittings of consecutive horizontal stages

Let `K` be a first-quadrant bicomplex in a preadditive category with a zero object and finite
coproducts. In each total degree, the inclusion `F_p → F_(p+1)` has a retraction onto the
lower-column summands.

In degree `p+1+q`, the new top-column projection has its summand inclusion as section. The
lower-coordinate projector plus the top-coordinate projector is the identity on that filtered
total. These maps give a split short complex, its exactness, and the cokernel universal
property of the top-column projection.
-/

@[expose] public section

open CategoryTheory Limits

attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

noncomputable section

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ))

/-- The degreewise retraction of a horizontal filtration successor.

Project stage `p+1` through the full total onto the summands belonging to stage `p` in total
degree `n`. -/
noncomputable def horizontalFilteredSuccRetraction (p n : ℕ) :
    horizontalFilteredTotalObj K (p + 1) n ⟶
      horizontalFilteredTotalObj K p n :=
  horizontalFilteredTotalToTotal K (p + 1) n ≫
    totalToHorizontalFilteredTotal K p n

/-- The retraction identity of a finite filtration-stage inclusion.

The inclusion of stage `p` into `p+1` followed by its lower-stage retraction is the identity
in every total degree. -/
@[reassoc (attr := simp)]
theorem horizontalFilteredTotalMap_succ_retraction (p n : ℕ) :
    horizontalFilteredTotalMap K (Nat.le_succ p) n ≫
      horizontalFilteredSuccRetraction K p n = 𝟙 _ := by
  unfold horizontalFilteredSuccRetraction
  have hmap := HomologicalComplex.congr_hom
    (K.partialTotalMap_comp_partialTotalι (Nat.le_succ p)) n
  simp only [HomologicalComplex.comp_f] at hmap
  change (K.partialTotalMap (Nat.le_succ p)).f n ≫
    (K.partialTotalι (p + 1)).f n ≫ totalToPartialTotal K p n = 𝟙 _
  rw [← Category.assoc, hmap]
  exact partialTotalι_f_comp_totalToPartialTotal K p n

/-- The section of a new top-column projection.

In total degree `p+1+q`, include bidegree `(p+1,q)` as the top summand of filtration stage
`p+1`. -/
noncomputable def horizontalFilteredTopSection (p q : ℕ) :
    (K.X (p + 1)).X q ⟶
      horizontalFilteredTotalObj K (p + 1) (p + 1 + q) :=
  horizontalFilteredTotalι K (p + 1) (p + 1 + q)
    (horizontalFilteredTopIndex (p + 1) q)

/-- The section identity of a new top-column projection.

The top section followed by top projection is the identity on `K_(p+1,q)`. -/
@[reassoc (attr := simp)]
theorem horizontalFilteredTopSection_projection (p q : ℕ) :
    horizontalFilteredTopSection K p q ≫
      horizontalFilteredTopProjection K (p + 1) q = 𝟙 _ :=
  horizontalFilteredTopι_topProjection K (p + 1) q

/-- The finite successor-stage short complex.

In total degree `p+1+q`, use inclusion of stage `p` into `p+1` followed by projection onto the
new top column. -/
noncomputable def horizontalFilteredSuccShortComplex (p q : ℕ) :
    ShortComplex C :=
  ShortComplex.mk
    (horizontalFilteredTotalMap K (Nat.le_succ p) (p + 1 + q))
    (horizontalFilteredTopProjection K (p + 1) q)
    (horizontalFilteredTotalMap_succ_topProjection K p q)

/-- The summand formula for a successor-stage retraction.

A summand with horizontal index at most `p` retracts to the same lower-stage summand; the new
top-column summand retracts to zero. -/
@[reassoc]
theorem horizontalFilteredTotalι_succRetraction
    (p n : ℕ) (idx : DownNatHorizontalFilteredFiber n (p + 1)) :
    horizontalFilteredTotalι K (p + 1) n idx ≫
        horizontalFilteredSuccRetraction K p n =
      if h : idx.val.val.1 ≤ p then
        horizontalFilteredTotalι K p n ⟨idx.1, h⟩
      else 0 := by
  unfold horizontalFilteredSuccRetraction
  have hto := horizontalFilteredTotalι_toTotal K (p + 1) n idx
  calc
    _ = (horizontalFilteredTotalι K (p + 1) n idx ≫
          horizontalFilteredTotalToTotal K (p + 1) n) ≫
        totalToHorizontalFilteredTotal K p n :=
      (Category.assoc _ _ _).symm
    _ = K.ιTotal (ComplexShape.down ℕ) idx.val.val.1 idx.val.val.2 n
          idx.val.property ≫ totalToHorizontalFilteredTotal K p n :=
      congrArg
        (fun z : (K.X idx.val.val.1).X idx.val.val.2 ⟶
            (K.total (ComplexShape.down ℕ)).X n =>
          z ≫ totalToHorizontalFilteredTotal K p n) hto
    _ = _ := by
      simpa only [totalToHorizontalFilteredTotal, horizontalFilteredTotalι] using
        ιTotal_totalToPartialTotal K p n idx.val.val.1 idx.val.val.2 idx.val.property

private theorem partialTotalComponent_eq_nativeRowIso
    (m : ℕ) (a : Fin (m + 1)) (j n : ℕ) (h : a.1 + j = n) :
    K.partialTotalComponent m a j n h =
      (K.partialTotalRowIsoAt m a).inv.f j ≫
        (K.firstStupidTrunc m).ιTotal (ComplexShape.down ℕ) a.1 j n h := by
  have hπ : (ComplexShape.down ℕ).π (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (a.1, j) = n := h
  let inclusion := (K.firstStupidTrunc m).ιTotal (ComplexShape.down ℕ) a.1 j n hπ
  change (K.partialTotalRowIsoAt m a).inv.f j ≫
      𝟙 (((K.firstStupidTrunc m).X a.1).X j) ≫ inclusion ≫
      𝟙 (((K.firstStupidTrunc m).total (ComplexShape.down ℕ)).X n) =
    (K.partialTotalRowIsoAt m a).inv.f j ≫ inclusion
  simp only [Category.id_comp, Category.comp_id]

private theorem horizontalFilteredTotalι_nativeSuccRetraction
    (p n : ℕ) (idx : DownNatHorizontalFilteredFiber n (p + 1)) :
    horizontalFilteredTotalι K (p + 1) n idx ≫ K.partialTotalSuccRetractionF p n =
      if ha : idx.val.val.1 ≤ p then horizontalFilteredTotalι K p n ⟨idx.1, ha⟩ else 0 := by
  let i := idx.val.val.1
  let j := idx.val.val.2
  have hdegree : i + j = n := idx.val.property
  have hπ : (ComplexShape.down ℕ).π (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (i, j) = n := hdegree
  let a : Fin (p + 1 + 1) := ⟨i, Nat.lt_succ_of_le idx.property⟩
  let upper := K.partialTotalRowIsoAt (p + 1) a
  let upperCell := (K.firstStupidTrunc (p + 1)).ιTotal (ComplexShape.down ℕ) i j n hπ
  let r := K.partialTotalSuccRetractionF p n
  let kept (h : i ≤ p) : (K.X i).X j ⟶ horizontalFilteredTotalObj K p n :=
    horizontalFilteredTotalι K p n ⟨idx.1, h⟩
  let dropped (_ : ¬ i ≤ p) : (K.X i).X j ⟶ horizontalFilteredTotalObj K p n := 0
  change horizontalFilteredTotalι K (p + 1) n idx ≫ r = dite (i ≤ p) kept dropped
  have hupper : horizontalFilteredTotalι K (p + 1) n idx = upper.inv.f j ≫ upperCell :=
    partialTotalComponent_eq_nativeRowIso K (p + 1) a j n hdegree
  have hstart : horizontalFilteredTotalι K (p + 1) n idx ≫ r =
      upper.inv.f j ≫ (upperCell ≫ r) :=
    Eq.trans (congrArg (fun f => f ≫ r) hupper) (Category.assoc _ _ _)
  by_cases ha : i ≤ p
  · let b : Fin (p + 1) := ⟨i, Nat.lt_succ_of_le ha⟩
    let lower := K.partialTotalRowIsoAt p b
    let lowerCell := (K.firstStupidTrunc p).ιTotal (ComplexShape.down ℕ) i j n hπ
    let oldRow := K.partialTotalSuccOldRowIso p b
    have hlower : kept ha = lower.inv.f j ≫ lowerCell :=
      partialTotalComponent_eq_nativeRowIso K p b j n hdegree
    have hret : upperCell ≫ r = oldRow.inv.f j ≫ lowerCell :=
      K.ιTotal_partialTotalSuccRetractionF p b j n hdegree
    have hold : oldRow = lower ≪≫ upper.symm := rfl
    have hrow : upper.inv ≫ oldRow.inv = lower.inv := by
      refine Eq.trans (congrArg (fun f => upper.inv ≫ f) (congrArg Iso.inv hold)) ?_
      simp only [Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id_assoc]
    have hcancel : upper.inv.f j ≫ oldRow.inv.f j = lower.inv.f j := by
      simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom hrow j
    have hcell : upper.inv.f j ≫ (upperCell ≫ r) = lower.inv.f j ≫ lowerCell :=
      Eq.trans (congrArg (fun f => upper.inv.f j ≫ f) hret)
        (Eq.trans (Category.assoc _ _ _).symm (congrArg (fun f => f ≫ lowerCell) hcancel))
    have hbranch : upper.inv.f j ≫ (upperCell ≫ r) = kept ha :=
      Eq.trans hcell hlower.symm
    exact Eq.trans hstart (Eq.trans hbranch (dite_eq_left (t := kept) (e := dropped) ha).symm)
  · have hret : upperCell ≫ r = 0 :=
      K.ιTotal_partialTotalSuccRetractionF_eq_zero p i j n hdegree ha
    have hbranch : upper.inv.f j ≫ (upperCell ≫ r) = dropped ha :=
      Eq.trans (congrArg (fun f => upper.inv.f j ≫ f) hret)
        (comp_zero (f := upper.inv.f j) (Z := horizontalFilteredTotalObj K p n))
    exact Eq.trans hstart (Eq.trans hbranch (dite_eq_right (t := kept) (e := dropped) ha).symm)

private theorem horizontalFilteredSuccRetraction_eq_native (p n : ℕ) :
    horizontalFilteredSuccRetraction K p n = K.partialTotalSuccRetractionF p n := by
  apply horizontalFilteredTotal_hom_ext K (p + 1) n
  intro idx
  exact Eq.trans (horizontalFilteredTotalι_succRetraction K p n idx)
    (horizontalFilteredTotalι_nativeSuccRetraction K p n idx).symm

/-- The complementary projector identity of a filtration successor.

On stage `p+1` in degree `p+1+q`, lower retraction followed by inclusion plus top projection
followed by section is the identity. -/
theorem horizontalFilteredSucc_complementary_id (p q : ℕ) :
    horizontalFilteredSuccRetraction K p (p + 1 + q) ≫
          horizontalFilteredTotalMap K (Nat.le_succ p) (p + 1 + q) +
        horizontalFilteredTopProjection K (p + 1) q ≫
          horizontalFilteredTopSection K p q =
      𝟙 _ := by
  let n := p + 1 + q
  let inclusion := K.partialTotalSuccInclusionF p n
  let projection := K.partialTotalRowQuotientF (p + 1) n
  let sectionMap := K.partialTotalRowQuotientSectionF (p + 1) n
  let e := K.totalRowXIso (p + 1) q n rfl
  have hlower :
      horizontalFilteredSuccRetraction K p n ≫ horizontalFilteredTotalMap K (Nat.le_succ p) n =
        K.partialTotalSuccRetractionF p n ≫ inclusion :=
    congrArg (fun f => f ≫ inclusion) (horizontalFilteredSuccRetraction_eq_native K p n)
  have hsection : horizontalFilteredTopSection K p q = e.inv ≫ sectionMap :=
    horizontalFilteredTopι_eq_native_section K (p + 1) q
  have hcancel : (projection ≫ e.hom) ≫ (e.inv ≫ sectionMap) = projection ≫ sectionMap := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have htop :
      horizontalFilteredTopProjection K (p + 1) q ≫ horizontalFilteredTopSection K p q =
        projection ≫ sectionMap :=
    Eq.trans (congrArg (fun f => (projection ≫ e.hom) ≫ f) hsection) hcancel
  exact Eq.trans (congrArg₂ (fun f g => f + g) hlower htop)
    (partialTotalSuccRetractionF_comp_map_f_add_quotientF_comp_sectionF K p n)

/-- The splitting data of a finite successor-stage short complex.

The lower-stage retraction and top-column section, with their complementary projector
identity, give a splitting of the successor short complex. -/
noncomputable def horizontalFilteredSuccSplitting (p q : ℕ) :
    (horizontalFilteredSuccShortComplex K p q).Splitting := by
  let S : ShortComplex C := horizontalFilteredSuccShortComplex K p q
  let r : S.X₂ ⟶ S.X₁ := horizontalFilteredSuccRetraction K p (p + 1 + q)
  let s : S.X₃ ⟶ S.X₂ := horizontalFilteredTopSection K p q
  have hfr : S.f ≫ r = 𝟙 S.X₁ :=
    horizontalFilteredTotalMap_succ_retraction K p (p + 1 + q)
  have hsg : s ≫ S.g = 𝟙 S.X₃ := horizontalFilteredTopSection_projection K p q
  have hid : r ≫ S.f + S.g ≫ s = 𝟙 S.X₂ := horizontalFilteredSucc_complementary_id K p q
  exact { r := r, s := s, f_r := hfr, s_g := hsg, id := hid }

/-- Exactness of a split finite filtration-successor sequence.

The successor-stage short complex is exact by its degreewise splitting. -/
theorem horizontalFilteredSuccShortComplex_exact (p q : ℕ) :
    (horizontalFilteredSuccShortComplex K p q).Exact :=
  (horizontalFilteredSuccSplitting K p q).exact

/-- The cokernel property of a finite successor top projection.

The top-column projection in degree `p+1+q` is a colimit cofork for the preceding-stage
inclusion. -/
noncomputable def horizontalFilteredTopProjectionIsCokernel (p q : ℕ) :
    IsColimit (CokernelCofork.ofπ
      (horizontalFilteredTopProjection K (p + 1) q)
      (horizontalFilteredTotalMap_succ_topProjection K p q)) :=
  (horizontalFilteredSuccSplitting K p q).gIsCokernel

end HomologicalComplex₂

end
