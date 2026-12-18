/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNatRows
public import MathlibExt.Algebra.Homology.CountableProductBand
public import MathlibExt.CategoryTheory.Preadditive.FiniteBandTwoBiproduct
public import MathlibExt.Algebra.Homology.CochainTwoColumnTranslation
import Mathlib.Tactic

/-!
# The actual adjacent two-column band of an original product total

The finite band between resolution cutoffs `p` and `p+2` retains the two
original product coordinates. Its differential has the original horizontal
entries and the single original signed vertical entry.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "K" => (M.total (.down ℤ)).unop

/-- The width-two band is formed from the original total and its native product coordinates. -/
def productTotalAdjacentTwoBand (p : ℕ) : CochainComplex C ℤ := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  exact countableProductBand K (productTotalNatFamily M) (productTotalNatTermIso M hneg)
    (productTotalNatDiagonal M) (productTotalNatEarlier M)
    (productTotalNatDifferential_rows M hneg) p (p + 2)

/-- Its degree object is the biproduct of the two original diagonal coordinates. -/
def productTotalAdjacentTwoBandTermIso (p : ℕ) (n : ℤ) :
    (productTotalAdjacentTwoBand M hneg p).X n ≅
      productTotalNatFamily M n p ⊞ productTotalNatFamily M n (p + 1) :=
  Pi.finiteBandTwoBiproductIso (productTotalNatFamily M n) p

/-- The actual left coordinate has the original horizontal differential. -/
theorem productTotalAdjacentTwoBand_d_left (p : ℕ) (n : ℤ) :
    (productTotalAdjacentTwoBand M hneg p).d n (n + 1) ≫
        Pi.π _ (Pi.finiteBandTwoLeft p) =
      Pi.π _ (Pi.finiteBandTwoLeft p) ≫ productTotalNatHorizontal M n p := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  have hk : ∀ k : Fin p, ¬p ≤ k.val := by
    intro k
    have := k.isLt
    omega
  simpa [productTotalAdjacentTwoBand, Pi.finiteBandTwoLeft,
    productTotalNatDiagonal, hk] using
      countableProductBand_d_π K (productTotalNatFamily M) (productTotalNatTermIso M hneg)
        (productTotalNatDiagonal M) (productTotalNatEarlier M)
        (productTotalNatDifferential_rows M hneg) p (p + 2) n (n + 1)
        (Pi.finiteBandTwoLeft p)

/-- The actual right coordinate has its horizontal entry and the original vertical entry. -/
theorem productTotalAdjacentTwoBand_d_right (p : ℕ) (n : ℤ) :
    (productTotalAdjacentTwoBand M hneg p).d n (n + 1) ≫
        Pi.π _ (Pi.finiteBandTwoRight p) =
      Pi.π _ (Pi.finiteBandTwoRight p) ≫ productTotalNatHorizontal M n (p + 1) +
        Pi.π _ (Pi.finiteBandTwoLeft p) ≫ productTotalNatVertical M n p := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  have hk : ∀ k : Fin p, ¬p ≤ k.val := by
    intro k
    have := k.isLt
    omega
  have h := countableProductBand_d_π K (productTotalNatFamily M)
    (productTotalNatTermIso M hneg) (productTotalNatDiagonal M) (productTotalNatEarlier M)
    (productTotalNatDifferential_rows M hneg) p (p + 2) n (n + 1)
    (Pi.finiteBandTwoRight p)
  simp only [Pi.finiteBandTwoRight] at h
  rw [Fin.sum_univ_succ] at h
  simpa [productTotalAdjacentTwoBand, Pi.finiteBandTwoLeft,
    productTotalNatDiagonal, productTotalNatEarlier, hk] using h

/-- The biproduct comparison carries the actual differential to its two original matrix rows. -/
theorem productTotalAdjacentTwoBand_d_matrix (p : ℕ) (n : ℤ) :
    (productTotalAdjacentTwoBand M hneg p).d n (n + 1) ≫
        (productTotalAdjacentTwoBandTermIso M hneg p (n + 1)).hom =
      (productTotalAdjacentTwoBandTermIso M hneg p n).hom ≫
        biprod.lift (biprod.fst ≫ productTotalNatHorizontal M n p)
          (biprod.snd ≫ productTotalNatHorizontal M n (p + 1) +
            biprod.fst ≫ productTotalNatVertical M n p) := by
  apply biprod.hom_ext
  · simpa only [Category.assoc, productTotalAdjacentTwoBandTermIso,
      Pi.finiteBandTwoBiproductIso_hom_fst, Pi.finiteBandTwoBiproductIso_hom_fst_assoc,
      biprod.lift_fst] using
        productTotalAdjacentTwoBand_d_left M hneg p n
  · simpa [Category.assoc, productTotalAdjacentTwoBandTermIso,
      Preadditive.comp_add] using productTotalAdjacentTwoBand_d_right M hneg p n

/-- The original cochain column in resolution degree `p`. -/
def productTotalResolutionColumn (p : ℕ) : CochainComplex C ℤ :=
  (M.flip.X (p : ℤ)).unop

/-- The original resolution-direction map between adjacent cochain columns. -/
def productTotalResolutionColumnMap (p : ℕ) :
    productTotalResolutionColumn M p ⟶ productTotalResolutionColumn M (p + 1) :=
  (M.flip.d ((p + 1 : ℕ) : ℤ) (p : ℤ)).unop

/-- The original adjacent band terms identify with the translated two-column matrix terms. -/
def productTotalAdjacentTwoBandColumnTermIso (p : ℕ) (n : ℤ) :
    (productTotalAdjacentTwoBand M hneg p).X n ≅
      (CochainComplex.translatedTwoColumnBand (productTotalResolutionColumnMap M p)
        (p : ℤ)).X n := by
  let L := (M.flip.X ((p + 1 : ℕ) : ℤ)).unop
  change (productTotalAdjacentTwoBand M hneg p).X n ≅
    (M.flip.X (p : ℤ)).unop.X (n - (p : ℤ)) ⊞ L.X (n - (p : ℤ) - 1)
  have hi : n - ((p + 1 : ℕ) : ℤ) = n - (p : ℤ) - 1 := by omega
  exact productTotalAdjacentTwoBandTermIso M hneg p n ≪≫
    biprod.mapIso (Iso.refl _) (L.XIsoOfEq hi)

/-- The actual adjacent product band is the translated matrix of its original column map. -/
def productTotalAdjacentTwoBandMatrixIso (p : ℕ) :
    productTotalAdjacentTwoBand M hneg p ≅
      CochainComplex.translatedTwoColumnBand (productTotalResolutionColumnMap M p) (p : ℤ) :=
  HomologicalComplex.Hom.isoOfComponents (productTotalAdjacentTwoBandColumnTermIso M hneg p)
    (by
      intro n m hnm
      change n + 1 = m at hnm
      subst m
      have h₁ : n + 1 - (p : ℤ) = n - (p : ℤ) + 1 := by omega
      have h₂ : n + 1 - ((p + 1 : ℕ) : ℤ) = n - (p : ℤ) := by omega
      have h₃ : n - ((p + 1 : ℕ) : ℤ) = n - (p : ℤ) - 1 := by omega
      simpa [productTotalAdjacentTwoBandColumnTermIso, productTotalResolutionColumnMap,
        productTotalResolutionColumn, CochainComplex.translatedTwoColumnBand,
        CochainComplex.twoColumnTranslationEmbedding, CochainComplex.twoColumnBand,
        CochainComplex.twoColumnStep, productTotalNatFamily, productTotalNatHorizontal,
        productTotalNatVertical, Nat.cast_add, Nat.cast_one, h₁, h₂, h₃,
        Category.assoc, add_comm] using (productTotalAdjacentTwoBand_d_matrix M hneg p n).symm)

/-- The original adjacent band has the earned translated native mapping-cone comparison. -/
def productTotalAdjacentTwoBandConeIso (p : ℕ) :
    productTotalAdjacentTwoBand M hneg p ≅
      ((CochainComplex.twoColumnTranslationEmbedding (p : ℤ)).restrictionFunctor C).obj
        (CochainComplex.mappingCocone (productTotalResolutionColumnMap M p)) :=
  productTotalAdjacentTwoBandMatrixIso M hneg p ≪≫
    CochainComplex.translatedTwoColumnMappingCoconeIso (productTotalResolutionColumnMap M p)
      (p : ℤ)

end HomologicalComplex₂
