/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.TotalExistence
public import Mathlib.Algebra.Homology.Embedding.Restriction

/-!
# Recovering integer rows from their natural-number restriction

An integer bicomplex whose negative rows are zero is recovered by
restricting its row index to natural numbers and extending by zero.
Nonnegative components use the extension coordinate isomorphisms;
negative components are isomorphisms between zero objects. This gives
an identification with the integer bicomplex from the vanishing negative rows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  (hB : ∀ (p q : ℤ), q < 0 → IsZero ((B.X p).X q))

include hB in
/-- Componentwise zero negative rows form zero integer chain complexes. -/
theorem integerRow_negative (q : ℤ) (hq : q < 0) : IsZero (B.flip.X q) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.hom_ext
  intro p
  exact (hB p q hq).eq_of_src _ _

/-- The natural-number row complex is the restriction of the integer row index. -/
abbrev integerRowsRestriction : ChainComplex (ChainComplex C ℤ) ℕ :=
  B.flip.restriction ComplexShape.embeddingDownNatToInt

/-- Extension of the restricted rows has the unaugmented integer-row value in every degree. -/
def extendRestrictionPointIso (q : ℤ) :
    ((integerRowsRestriction B).extend ComplexShape.embeddingDownNatToInt).X q ≅
      B.flip.X q := by
  cases q with
  | negSucc m =>
      exact ((integerRowsRestriction B).isZero_extend_X
        ComplexShape.embeddingDownNatToInt (Int.negSucc m) (by
          intro n
          change (n : ℤ) ≠ Int.negSucc m
          omega)).iso (integerRow_negative B hB (Int.negSucc m) (by omega))
  | ofNat m =>
      exact (integerRowsRestriction B).extendXIso ComplexShape.embeddingDownNatToInt
        (rfl : (m : ℤ) = m)

/-- Restriction and zero extension recover the integer complex of rows. -/
def extendRestrictionRowsIso :
    (integerRowsRestriction B).extend ComplexShape.embeddingDownNatToInt ≅ B.flip :=
  HomologicalComplex.Hom.isoOfComponents (extendRestrictionPointIso B hB)
    (fun i j hij => by
      cases i with
      | negSucc m =>
          exact ((integerRowsRestriction B).isZero_extend_X
            ComplexShape.embeddingDownNatToInt (Int.negSucc m) (by
              intro n
              change (n : ℤ) ≠ Int.negSucc m
              omega)).eq_of_src _ _
      | ofNat m =>
          cases j with
          | negSucc n =>
              exact (integerRow_negative B hB (Int.negSucc n) (by omega)).eq_of_tgt _ _
          | ofNat n =>
              change
                ((integerRowsRestriction B).extendXIso ComplexShape.embeddingDownNatToInt
                  (rfl : ComplexShape.embeddingDownNatToInt.f m =
                    ComplexShape.embeddingDownNatToInt.f m)).hom ≫
                    (integerRowsRestriction B).d m n =
                  ((integerRowsRestriction B).extend ComplexShape.embeddingDownNatToInt).d
                      (ComplexShape.embeddingDownNatToInt.f m)
                      (ComplexShape.embeddingDownNatToInt.f n) ≫
                    ((integerRowsRestriction B).extendXIso ComplexShape.embeddingDownNatToInt
                      (rfl : ComplexShape.embeddingDownNatToInt.f n =
                        ComplexShape.embeddingDownNatToInt.f n)).hom
              rw [(integerRowsRestriction B).extend_d_eq
                ComplexShape.embeddingDownNatToInt
                (rfl : ComplexShape.embeddingDownNatToInt.f m =
                  ComplexShape.embeddingDownNatToInt.f m)
                (rfl : ComplexShape.embeddingDownNatToInt.f n =
                  ComplexShape.embeddingDownNatToInt.f n)]
              simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Exchanging the indices recovers the unaugmented integer bicomplex. -/
def recoveredBicomplexIso : originalBicomplex (integerRowsRestriction B) ≅ B :=
  (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)).mapIso
    (extendRestrictionRowsIso B hB)

/-- In a nonnegative row, the recovery map is the extension coordinate map. -/
theorem extendRestrictionRowsIso_hom_f_nonnegative (m : ℕ) :
    (extendRestrictionRowsIso B hB).hom.f (m : ℤ) =
      ((integerRowsRestriction B).extendXIso ComplexShape.embeddingDownNatToInt
        (rfl : (m : ℤ) = m)).hom := rfl

/-- The recovery map at a negative row is the unique map between the two zero objects. -/
theorem extendRestrictionRowsIso_hom_f_negative (q : ℤ) (hq : q < 0) :
    (extendRestrictionRowsIso B hB).hom.f q = 0 :=
  ((integerRowsRestriction B).isZero_extend_X ComplexShape.embeddingDownNatToInt q
    (by intro m; change (m : ℤ) ≠ q; omega)).eq_of_src _ _

/-- An integer total with zero negative rows supplies the total of the recovered rows. -/
theorem restrictedOriginalHasTotal
    (hB : ∀ (p q : ℤ), q < 0 → IsZero ((B.X p).X q))
    [B.HasTotal (ComplexShape.down ℤ)] :
    (originalBicomplex (integerRowsRestriction B)).HasTotal (ComplexShape.down ℤ) := by
  exact HomologicalComplex₂.hasTotal_of_iso
    (e := (recoveredBicomplexIso B hB).symm) (c₁₂ := ComplexShape.down ℤ)

/-- The recovered total is isomorphic to the integer bicomplex total. -/
def recoveredTotalIso [B.HasTotal (ComplexShape.down ℤ)] :
    letI := restrictedOriginalHasTotal B hB;
    originalTotal (integerRowsRestriction B) ≅ B.total (ComplexShape.down ℤ) := by
  letI := restrictedOriginalHasTotal B hB
  exact
    { hom := HomologicalComplex₂.total.map (recoveredBicomplexIso B hB).hom
        (ComplexShape.down ℤ)
      inv := HomologicalComplex₂.total.map (recoveredBicomplexIso B hB).inv
        (ComplexShape.down ℤ)
      hom_inv_id := by
        rw [← HomologicalComplex₂.total.map_comp, Iso.hom_inv_id,
          HomologicalComplex₂.total.map_id]
      inv_hom_id := by
        rw [← HomologicalComplex₂.total.map_comp, Iso.inv_hom_id,
          HomologicalComplex₂.total.map_id] }

end HomologicalComplex₂.NatRowAugmentation
