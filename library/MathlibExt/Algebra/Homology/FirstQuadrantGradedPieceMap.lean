/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.FirstQuadrantGradedPiece

/-!
# Projection maps to directly reindexed horizontal columns

Let `K` be a first-quadrant bicomplex in a preadditive category with a zero object and finite
coproducts. Reindex vertical column `p` along `q ↦ -p-q` and multiply its differential by
`(-1)^p` to obtain the direct-column cochain complex.

The top-column projections from complete filtration stage `p` commute with this signed
differential. They are zero above cochain degree `-p`; in supported degrees they use vertical
coordinate `(-p-i).toNat`. Together the projections form a cochain map in every integer
degree.

The direct presentation is isomorphic to the native signed total row extended to cochain
degrees, and to the shifted-column presentation. Both comparisons preserve the vertical
coordinates and the signed adjacent differential.
-/

@[expose] public section

open CategoryTheory Limits CategoryTheory.Pretriangulated

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ))

/-- The vertical coordinate of a supported column degree.

At cochain degree `-p-q`, the column-degree function returns `q`. -/
@[simp]
theorem horizontalColumnDegree_eq (p q : ℕ) :
    horizontalColumnDegree p (-(p : ℤ) - q) = q := by
  unfold horizontalColumnDegree
  omega

/-- The directly reindexed signed vertical column complex.

Extend column `p` along `q ↦ -p-q` and multiply its cochain differential by the sign unit
`(-1)^p`. -/
noncomputable def horizontalDirectColumnCochain (p : ℕ) :
    CochainComplex C ℤ where
  X := ((K.X p).extend (ComplexShape.embeddingUpIntLE (-(p : ℤ)))).X
  d i j := (p : ℤ).negOnePow •
    ((K.X p).extend (ComplexShape.embeddingUpIntLE (-(p : ℤ)))).d i j
  shape i j h := by
    rw [((K.X p).extend (ComplexShape.embeddingUpIntLE (-(p : ℤ)))).shape i j h,
      smul_zero]
  d_comp_d' i j k hij hjk := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]
    rw [HomologicalComplex.d_comp_d, smul_zero]

/-- The degree-object isomorphism of a direct signed column.

The direct-column object at degree `-p-q` is isomorphic to bidegree `K_(p,q)`. -/
noncomputable def horizontalDirectColumnCochainXIso (p q : ℕ) :
    (horizontalDirectColumnCochain K p).X (-(p : ℤ) - q) ≅
      (K.X p).X q :=
  (K.X p).extendXIso (ComplexShape.embeddingUpIntLE (-(p : ℤ))) (by
    simp only [ComplexShape.embeddingUpIntLE_f])

omit [HasFiniteCoproducts C] in
/-- The support bound of a direct-column cochain complex.

The direct column is zero in cochain degrees strictly above `-p`. -/
theorem horizontalDirectColumnCochain_isZero_X_of_lt
    (p : ℕ) (i : ℤ) (hi : -(p : ℤ) < i) :
    IsZero ((horizontalDirectColumnCochain K p).X i) :=
  (K.X p).isZero_extend_X (ComplexShape.embeddingUpIntLE (-(p : ℤ))) i
    (by simpa only [ComplexShape.notMem_range_embeddingUpIntLE_iff] using hi)

omit [HasFiniteCoproducts C] in
/-- The vertical differential in direct-column degree coordinates.

The direct differential from `-p-(q+1)` to `-p-q`, transported to vertical column objects, is
`ε₂(p,q+1)` times the vertical boundary, with standard sign `(-1)^p`. -/
@[reassoc]
theorem horizontalDirectColumnCochainXIso_inv_d_hom (p q : ℕ) :
    (horizontalDirectColumnCochainXIso K p (q + 1)).inv ≫
        (horizontalDirectColumnCochain K p).d (-(p : ℤ) - (q + 1))
          (-(p : ℤ) - q) ≫
        (horizontalDirectColumnCochainXIso K p q).hom =
      ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q := by
  dsimp [horizontalDirectColumnCochain, horizontalDirectColumnCochainXIso]
  rw [HomologicalComplex.extend_d_eq
    (i := q + 1) (j := q)
    (hi := by simp only [ComplexShape.embeddingUpIntLE_f]; omega)
    (hj := by simp only [ComplexShape.embeddingUpIntLE_f])]
  simp
  all_goals congr 1


omit [HasFiniteCoproducts C] in
private theorem horizontalDirectColumnCochainXIso_inv_d_hom_natCast (p q : ℕ) :
    (horizontalDirectColumnCochainXIso K p (q + 1)).inv ≫
      (horizontalDirectColumnCochain K p).d
        (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)) (-(p : ℤ) - q) ≫
      (horizontalDirectColumnCochainXIso K p q).hom =
    ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q := by
  let e := ComplexShape.embeddingUpIntLE (-(p : ℤ))
  have hqd : e.f (q + 1) = -(p : ℤ) - ((q + 1 : ℕ) : ℤ) := by
    simp only [e, ComplexShape.embeddingUpIntLE_f]
  have hq : e.f q = -(p : ℤ) - q := by
    simp only [e, ComplexShape.embeddingUpIntLE_f]
  have hd := (K.X p).extend_d_eq e hqd hq
  have hcoordinate := congrArg
    (fun f : ((K.X p).extend e).X (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)) ⟶
        ((K.X p).extend e).X (-(p : ℤ) - q) =>
      (horizontalDirectColumnCochainXIso K p (q + 1)).inv ≫
        ((p : ℤ).negOnePow • f) ≫ (horizontalDirectColumnCochainXIso K p q).hom) hd
  refine Eq.trans hcoordinate ?_
  dsimp [horizontalDirectColumnCochainXIso, e]
  simp
  all_goals congr 1


/-- Coordinates on the canonical signed row after zero extension to integer
cochain degrees. Row degree q has cochain degree −p−q. -/
noncomputable def horizontalTotalRowCochainXIso (p q : ℕ) :
    ((K.totalRow p).extend ComplexShape.embeddingDownNat).X (-(p : ℤ) - q) ≅
      (K.X p).X q :=
  (K.totalRow p).extendXIso ComplexShape.embeddingDownNat
      (i := p + q) (by simp; omega) ≪≫
    K.totalRowXIso p q (p + q) rfl

/-- The zero extension of the signed total row is zero above cochain degree −p;
there is no vertical entry q with −p−q greater than −p. -/
theorem horizontalTotalRowCochain_isZero_X_of_lt
    (p : ℕ) (i : ℤ) (hi : -(p : ℤ) < i) :
    IsZero (((K.totalRow p).extend ComplexShape.embeddingDownNat).X i) := by
  by_cases hpos : 0 < i
  · exact (K.totalRow p).isZero_extend_X ComplexShape.embeddingDownNat i
      (fun n hn => by
        simp only [ComplexShape.embeddingDownNat_f] at hn
        omega)
  · have hn : -(Int.toNat (-i) : ℤ) = i := by omega
    exact (K.totalRow_isZero_X p (Int.toNat (-i)) (by omega)).of_iso
      ((K.totalRow p).extendXIso ComplexShape.embeddingDownNat
        (i := Int.toNat (-i)) (by simpa only [ComplexShape.embeddingDownNat_f] using hn))

@[reassoc]
private theorem horizontalTotalRowCochainXIso_inv_d_hom (p q : ℕ) :
    (horizontalTotalRowCochainXIso K p (q + 1)).inv ≫
      ((K.totalRow p).extend ComplexShape.embeddingDownNat).d
        (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)) (-(p : ℤ) - q) ≫
      (horizontalTotalRowCochainXIso K p q).hom =
    ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q := by
  have hqd : ComplexShape.embeddingDownNat.f (p + (q + 1)) =
      -(p : ℤ) - ((q + 1 : ℕ) : ℤ) := by
    simp only [ComplexShape.embeddingDownNat_f] <;> omega
  unfold horizontalTotalRowCochainXIso
  rw [HomologicalComplex.extend_d_eq
    (i := p + (q + 1)) (j := p + q) (hi := hqd)
    (hj := by simp only [ComplexShape.embeddingDownNat_f]; omega)]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [K.totalRow_d_eq p (q + 1) q (p + (q + 1)) (p + q) rfl rfl]
  simp
  all_goals congr 1

/-- The coordinate isomorphism in an integer degree. On the support it transports the given
component along the degree equality. Above the support it uses the zero-object isomorphism. -/
protected noncomputable def horizontalColumnCoordinateComponent
    {L M : CochainComplex C ℤ} (p : ℕ)
    (e : ∀ q : ℕ, L.X (-(p : ℤ) - q) ≅ M.X (-(p : ℤ) - q))
    (hL : ∀ i, -(p : ℤ) < i → IsZero (L.X i))
    (hM : ∀ i, -(p : ℤ) < i → IsZero (M.X i)) (i : ℤ) : L.X i ≅ M.X i :=
  if hi : i ≤ -(p : ℤ) then
    eqToIso (congrArg L.X (horizontalColumnDegree_spec p i hi)) ≪≫
      e (horizontalColumnDegree p i) ≪≫
      (eqToIso (congrArg M.X (horizontalColumnDegree_spec p i hi))).symm
  else (hL i (by omega)).iso (hM i (by omega))

private theorem horizontalColumnCoordinateComponent_supported
    {L M : CochainComplex C ℤ} (p : ℕ)
    (e : ∀ q : ℕ, L.X (-(p : ℤ) - q) ≅ M.X (-(p : ℤ) - q))
    (hL : ∀ i, -(p : ℤ) < i → IsZero (L.X i))
    (hM : ∀ i, -(p : ℤ) < i → IsZero (M.X i)) (q : ℕ) :
    _root_.HomologicalComplex₂.horizontalColumnCoordinateComponent p e hL hM
      (-(p : ℤ) - q) = e q := by
  have hi : -(p : ℤ) - q ≤ -(p : ℤ) := by omega
  have htransport (r : ℕ) (hr : r = q) (h : -(p : ℤ) - q = -(p : ℤ) - r) :
      eqToIso (congrArg L.X h) ≪≫ e r ≪≫ (eqToIso (congrArg M.X h)).symm = e q := by
    subst r
    simp
  unfold _root_.HomologicalComplex₂.horizontalColumnCoordinateComponent
  rw [dite_eq_left hi]
  exact htransport _ (horizontalColumnDegree_eq p q) (horizontalColumnDegree_spec p _ hi)

/-- A coordinate comparison on the supported column degrees determines a
cochain isomorphism when it respects the signed adjacent differential. -/
protected noncomputable def horizontalColumnIsoOfCoordinates
    {L M : CochainComplex C ℤ} (p : ℕ)
    (e : ∀ q : ℕ, L.X (-(p : ℤ) - q) ≅ M.X (-(p : ℤ) - q))
    (hL : ∀ i, -(p : ℤ) < i → IsZero (L.X i))
    (hM : ∀ i, -(p : ℤ) < i → IsZero (M.X i))
    (hd : ∀ q : ℕ, (e (q + 1)).hom ≫
        M.d (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)) (-(p : ℤ) - q) =
      L.d (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)) (-(p : ℤ) - q) ≫ (e q).hom) : L ≅ M :=
  HomologicalComplex.Hom.isoOfComponents
    (_root_.HomologicalComplex₂.horizontalColumnCoordinateComponent p e hL hM) (by
      intro i j hij
      by_cases hj : j ≤ -(p : ℤ)
      · obtain ⟨q, hj'⟩ : ∃ q : ℕ, j = -(p : ℤ) - q :=
          ⟨horizontalColumnDegree p j, horizontalColumnDegree_spec p j hj⟩
        have hi' : i = -(p : ℤ) - ((q + 1 : ℕ) : ℤ) := by
          change i + 1 = j at hij
          omega
        rw [hi', hj', horizontalColumnCoordinateComponent_supported p e hL hM (q + 1),
          horizontalColumnCoordinateComponent_supported p e hL hM q]
        exact hd q
      · exact (hM j (by omega)).eq_of_tgt _ _)

/-- The directly reindexed signed column is the canonical signed total row,
zero extended from total chain degree n to cochain degree −n. This preserves
the sign (−1)^p and places the vertical entry q in degree −p−q. -/
noncomputable def horizontalDirectColumnTotalRowIso (p : ℕ) :
    horizontalDirectColumnCochain K p ≅
      (K.totalRow p).extend ComplexShape.embeddingDownNat :=
  _root_.HomologicalComplex₂.horizontalColumnIsoOfCoordinates (C := C) p
    (fun q => horizontalDirectColumnCochainXIso K p q ≪≫
      (horizontalTotalRowCochainXIso K p q).symm)
    (horizontalDirectColumnCochain_isZero_X_of_lt K p)
    (horizontalTotalRowCochain_isZero_X_of_lt K p) (by
      intro q
      apply (cancel_epi (horizontalDirectColumnCochainXIso K p (q + 1)).inv).1
      apply (cancel_mono (horizontalTotalRowCochainXIso K p q).hom).1
      simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
          (horizontalTotalRowCochainXIso_inv_d_hom K p q).trans
            (horizontalDirectColumnCochainXIso_inv_d_hom_natCast K p q).symm)

private theorem horizontalSignedDifferential_eqToIso
    (L : CochainComplex C ℤ) {a b a' b' : ℤ}
    (ha : a = a') (hb : b = b') (s : ℤˣ) :
    (L.XIsoOfEq ha).inv ≫ (s • L.d a b) ≫ (L.XIsoOfEq hb).hom =
      s • L.d a' b' := by
  subst a'
  subst b'
  simp

private theorem horizontalColumnCochainXIso_inv_d_hom (p q : ℕ) :
    (horizontalColumnCochainXIso K p (q + 1)).inv ≫
      (horizontalColumnCochain K p).d
        (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)) (-(p : ℤ) - q) ≫
      (horizontalColumnCochainXIso K p q).hom =
    ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q := by
  let L := (K.X p).extend ComplexShape.embeddingDownNat
  have hs : (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)) + p = -((q + 1 : ℕ) : ℤ) := by omega
  have ht : (-(p : ℤ) - q) + p = -(q : ℤ) := by omega
  have hshift :
      (CochainComplex.shiftFunctorObjXIso L (p : ℤ)
        (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)) (-((q + 1 : ℕ) : ℤ)) hs.symm).inv ≫
      (horizontalColumnCochain K p).d
        (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)) (-(p : ℤ) - q) ≫
      (CochainComplex.shiftFunctorObjXIso L (p : ℤ)
        (-(p : ℤ) - q) (-(q : ℤ)) ht.symm).hom =
      (p : ℤ).negOnePow • L.d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)) := by
    change (L.XIsoOfEq hs).inv ≫
      ((p : ℤ).negOnePow • L.d _ _) ≫ (L.XIsoOfEq ht).hom = _
    exact horizontalSignedDifferential_eqToIso L hs ht (p : ℤ).negOnePow
  have hcoordinate := congrArg
    (fun f => ((K.X p).extendXIso ComplexShape.embeddingDownNat
      (i := q + 1) (by simp)).inv ≫ f ≫
      ((K.X p).extendXIso ComplexShape.embeddingDownNat
        (i := q) (by simp)).hom) hshift
  have hvertical :
      ((K.X p).extendXIso ComplexShape.embeddingDownNat
        (i := q + 1) (by simp)).inv ≫
      ((p : ℤ).negOnePow • L.d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ))) ≫
      ((K.X p).extendXIso ComplexShape.embeddingDownNat
        (i := q) (by simp)).hom =
      ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (ComplexShape.down ℕ) (p, q + 1) • (K.X p).d (q + 1) q := by
    rw [HomologicalComplex.extend_d_eq
      (i := q + 1) (j := q)
      (hi := by simp only [ComplexShape.embeddingDownNat_f])
      (hj := by simp only [ComplexShape.embeddingDownNat_f])]
    simp
    all_goals congr 1
  simpa only [horizontalColumnCochainXIso, Iso.trans_inv,
    Iso.trans_hom, Category.assoc, L] using hcoordinate.trans hvertical

/-- The shift-functor presentation of column p agrees with its directly
reindexed presentation, with the same vertical entries and sign (−1)^p.
Thus both public column families describe one cochain complex. -/
noncomputable def horizontalColumnCochainDirectIso (p : ℕ) :
    horizontalColumnCochain K p ≅ horizontalDirectColumnCochain K p :=
  _root_.HomologicalComplex₂.horizontalColumnIsoOfCoordinates (C := C) p
    (fun q => horizontalColumnCochainXIso K p q ≪≫
      (horizontalDirectColumnCochainXIso K p q).symm)
    (horizontalColumnCochain_isZero_X_of_lt K p)
    (horizontalDirectColumnCochain_isZero_X_of_lt K p) (by
      intro q
      apply (cancel_epi (horizontalColumnCochainXIso K p (q + 1)).inv).1
      apply (cancel_mono (horizontalDirectColumnCochainXIso K p q).hom).1
      simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
          (horizontalDirectColumnCochainXIso_inv_d_hom_natCast K p q).trans
            (horizontalColumnCochainXIso_inv_d_hom K p q).symm)

@[reassoc]
theorem horizontalDirectColumnTotalRowIso_hom_coordinate (p q : ℕ) :
    (horizontalDirectColumnCochainXIso K p q).inv ≫
      (horizontalDirectColumnTotalRowIso K p).hom.f (-(p : ℤ) - q) =
    (horizontalTotalRowCochainXIso K p q).inv := by
  let e (r : ℕ) := horizontalDirectColumnCochainXIso K p r ≪≫
    (horizontalTotalRowCochainXIso K p r).symm
  have hcomponent : (horizontalDirectColumnTotalRowIso K p).hom.f (-(p : ℤ) - q) =
      (e q).hom := by
    change (_root_.HomologicalComplex₂.horizontalColumnCoordinateComponent p e
      (horizontalDirectColumnCochain_isZero_X_of_lt K p)
      (horizontalTotalRowCochain_isZero_X_of_lt K p) (-(p : ℤ) - q)).hom = (e q).hom
    exact congrArg Iso.hom
      (horizontalColumnCoordinateComponent_supported p e
        (horizontalDirectColumnCochain_isZero_X_of_lt K p)
        (horizontalTotalRowCochain_isZero_X_of_lt K p) q)
  simp only [hcomponent, e, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]


/-- The complete-stage projection in one direct-column degree.

At cochain degree `-p-q`, project the complete upper stage through its finite-stage
presentation to the direct column. -/
noncomputable def horizontalDirectColumnProjectionComponent (p q : ℕ) :
    ((horizontalCompleteFiltrationCochainDiagram K).obj
      (horizontalFirstPageUpperIndex p)).X (-(p : ℤ) - q) ⟶
        (horizontalDirectColumnCochain K p).X (-(p : ℤ) - q) :=
  (horizontalCompleteFiltrationCochainUpperIso K p).hom.f (-(p : ℤ) - q) ≫
    ((horizontalFilteredTotalComplex K p).extendXIso
      ComplexShape.embeddingDownNat
      (i := p + q) (i' := -(p : ℤ) - q) (by simp; omega)).hom ≫
    horizontalFilteredTopProjection K p q ≫
    (horizontalDirectColumnCochainXIso K p q).inv

/-- The direct-column projection in an arbitrary cochain degree.

For `i ≤ -p`, use the component at vertical degree `(-p-i).toNat`; for `i>-p`, use the zero
map. -/
noncomputable def horizontalDirectColumnProjection (p : ℕ) (i : ℤ) :
    ((horizontalCompleteFiltrationCochainDiagram K).obj
      (horizontalFirstPageUpperIndex p)).X i ⟶
        (horizontalDirectColumnCochain K p).X i := by
  by_cases hi : i ≤ -(p : ℤ)
  · exact eqToHom (congrArg
      (fun j => ((horizontalCompleteFiltrationCochainDiagram K).obj
        (horizontalFirstPageUpperIndex p)).X j)
          (horizontalColumnDegree_spec p i hi)) ≫
      horizontalDirectColumnProjectionComponent K p (horizontalColumnDegree p i) ≫
      eqToHom (congrArg
        (fun j => (horizontalDirectColumnCochain K p).X j)
          (horizontalColumnDegree_spec p i hi).symm)
  · exact 0

/-- The supported formula for direct-column projection.

If `i ≤ -p`, the arbitrary-degree projection is its supported component transported through
the column-degree equalities. -/
theorem horizontalDirectColumnProjection_eq_of_le (p : ℕ) (i : ℤ)
    (hi : i ≤ -(p : ℤ)) :
    horizontalDirectColumnProjection K p i =
      eqToHom (congrArg
        (fun j => ((horizontalCompleteFiltrationCochainDiagram K).obj
          (horizontalFirstPageUpperIndex p)).X j)
            (horizontalColumnDegree_spec p i hi)) ≫
        horizontalDirectColumnProjectionComponent K p (horizontalColumnDegree p i) ≫
        eqToHom (congrArg
          (fun j => (horizontalDirectColumnCochain K p).X j)
            (horizontalColumnDegree_spec p i hi).symm) := by
  unfold horizontalDirectColumnProjection
  rw [dite_eq_left hi]

/-- The zero direct-column projection above support.

If `i>-p`, the direct-column projection in degree `i` is zero. -/
theorem horizontalDirectColumnProjection_eq_zero_of_lt (p : ℕ) (i : ℤ)
    (hi : -(p : ℤ) < i) :
    horizontalDirectColumnProjection K p i = 0 := by
  unfold horizontalDirectColumnProjection
  rw [dite_eq_right (by lia)]

/-- The direct-column projection at a displayed supported bidegree.

At degree `-p-q`, the arbitrary-degree projection is the component indexed by `(p,q)`. -/
theorem horizontalDirectColumnProjection_eq_component (p q : ℕ) :
    horizontalDirectColumnProjection K p (-(p : ℤ) - q) =
      horizontalDirectColumnProjectionComponent K p q := by
  unfold horizontalDirectColumnProjection
  rw [dite_eq_left (show -(p : ℤ) - q ≤ -(p : ℤ) by omega)]
  simp [horizontalColumnDegree]

/-- Differential compatibility of supported direct-column projections.

The projection components in consecutive supported degrees commute with the complete-stage
differential and signed direct-column differential. -/
theorem horizontalDirectColumnProjectionComponent_comm (p q : ℕ) :
    horizontalDirectColumnProjectionComponent K p (q + 1) ≫
        (horizontalDirectColumnCochain K p).d (-(p : ℤ) - (q + 1))
          (-(p : ℤ) - q) =
      ((horizontalCompleteFiltrationCochainDiagram K).obj
        (horizontalFirstPageUpperIndex p)).d (-(p : ℤ) - (q + 1))
          (-(p : ℤ) - q) ≫
        horizontalDirectColumnProjectionComponent K p q := by
  apply (cancel_mono (horizontalDirectColumnCochainXIso K p q).hom).1
  dsimp [horizontalDirectColumnProjectionComponent]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [horizontalDirectColumnCochainXIso_inv_d_hom]
  have hU := (horizontalCompleteFiltrationCochainUpperIso K p).hom.comm
    (-(p : ℤ) - (q + 1)) (-(p : ℤ) - q)
  have hExt := (horizontalFilteredTotalComplex K p).extend_d_eq
    ComplexShape.embeddingDownNat
    (i := p + q + 1) (j := p + q)
    (i' := -(p : ℤ) - (q + 1)) (j' := -(p : ℤ) - q)
    (hi := by rw [ComplexShape.embeddingDownNat_f]; push_cast; omega)
    (hj := by rw [ComplexShape.embeddingDownNat_f]; push_cast; omega)
  change ((horizontalFilteredTotalComplex K p).extend
      ComplexShape.embeddingDownNat).d (-(p : ℤ) - (q + 1))
        (-(p : ℤ) - q) =
    ((horizontalFilteredTotalComplex K p).extendXIso
      ComplexShape.embeddingDownNat
      (i := p + q + 1) (i' := -(p : ℤ) - (q + 1))
      (by rw [ComplexShape.embeddingDownNat_f]; push_cast; omega)).hom ≫
      horizontalFilteredTotalD K p (p + q + 1) (p + q) ≫
      ((horizontalFilteredTotalComplex K p).extendXIso
        ComplexShape.embeddingDownNat
        (i := p + q) (i' := -(p : ℤ) - q)
        (by rw [ComplexShape.embeddingDownNat_f]; push_cast; omega)).inv at hExt
  conv_rhs =>
    rw [← Category.assoc, ← hU, hExt]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [horizontalFilteredTotalD_topProjection]

/-- The complete-stage cochain map onto a direct column.

The supported projection components and zero unsupported components assemble into a cochain
map from the complete upper stage. -/
noncomputable def horizontalDirectColumnProjectionMap (p : ℕ) :
    (horizontalCompleteFiltrationCochainDiagram K).obj
        (horizontalFirstPageUpperIndex p) ⟶
      horizontalDirectColumnCochain K p where
  f := horizontalDirectColumnProjection K p
  comm' := by
    intro i j hij
    by_cases hj : -(p : ℤ) < j
    · exact (horizontalDirectColumnCochain_isZero_X_of_lt K p j hj).eq_of_tgt _ _
    · have hjle : j ≤ -(p : ℤ) := by lia
      have hiRel : i + 1 = j := by simpa only [ComplexShape.up_Rel] using hij
      have hile : i ≤ -(p : ℤ) := by lia
      obtain ⟨q, hjEq⟩ : ∃ q : ℕ, j = -(p : ℤ) - q :=
        ⟨horizontalColumnDegree p j,
          horizontalColumnDegree_spec p j hjle⟩
      have hiEq : i = -(p : ℤ) - ((q + 1 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [hiEq, hjEq]
      rw [horizontalDirectColumnProjection_eq_component K p (q + 1),
        horizontalDirectColumnProjection_eq_component K p q]
      exact horizontalDirectColumnProjectionComponent_comm K p q

end HomologicalComplex₂

end
