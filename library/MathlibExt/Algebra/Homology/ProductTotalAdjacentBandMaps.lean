/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalAdjacentTwoBand
public import MathlibExt.CategoryTheory.Preadditive.FiniteBandOneCoordinate
public import MathlibExt.Algebra.Homology.CountableProductBandNaturality
public import MathlibExt.Algebra.Homology.CountableProductPrefixCoherence
public import MathlibExt.Algebra.Homology.CochainTwoColumnHomologySequence
import Mathlib.Tactic

/-! # Canonical one-column maps of the original adjacent product band -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg
local notation "πB" l u => countableProductBandProjection K X χ b a hr l u
local notation "πP" l => countableProductPrefixProjection K X χ b a hr l

/-- The translated lower column has exactly the next original column indices. -/
def translatedLowerColumnIso (L : CochainComplex C ℤ) (p : ℤ) :
    ((CochainComplex.twoColumnTranslationEmbedding (p + 1)).restrictionFunctor C).obj L ≅
      ((CochainComplex.twoColumnTranslationEmbedding p).restrictionFunctor C).obj
        (CochainComplex.twoColumnLower (L := L)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => L.XIsoOfEq (show n - (p + 1) = n - p - 1 by omega))
    (by
      intro n m hnm
      change n + 1 = m at hnm
      subst m
      have he : n - p + 1 = n + 1 - p := by omega
      have he' : n + 1 - p - 1 = n - p := by omega
      simp [CochainComplex.twoColumnTranslationEmbedding, CochainComplex.twoColumnLower,
        CochainComplex.of.d, sub_sub, he, he'])

/-- The original adjacent single-column band. -/
def productTotalOneBand (p : ℕ) : CochainComplex C ℤ := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  exact countableProductBand K X χ b a hr p (p + 1)

/-- Its term is its unique original product coordinate. -/
def productTotalOneBandTermIso (p : ℕ) (n : ℤ) :
    (productTotalOneBand M hneg p).X n ≅ X n p :=
  Pi.finiteBandOneCoordinateIso (X n) p

/-- The original one-column differential is its horizontal differential. -/
theorem productTotalOneBand_d_column (p : ℕ) (n : ℤ) :
    (productTotalOneBand M hneg p).d n (n + 1) ≫ Pi.π _ (Pi.finiteBandOneIndex p) =
      Pi.π _ (Pi.finiteBandOneIndex p) ≫ productTotalNatHorizontal M n p := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  have hk : ∀ k : Fin p, ¬p ≤ k.val := by
    intro k
    have := k.isLt
    omega
  simpa [productTotalOneBand, Pi.finiteBandOneIndex, productTotalNatDiagonal, hk] using
    countableProductBand_d_π K X χ b a hr p (p + 1) n (n + 1) (Pi.finiteBandOneIndex p)

/-- The original one-column band is the integer-translated original cochain column. -/
def productTotalOneBandColumnIso (p : ℕ) :
    productTotalOneBand M hneg p ≅
      ((CochainComplex.twoColumnTranslationEmbedding (p : ℤ)).restrictionFunctor C).obj
        (productTotalResolutionColumn M p) :=
  HomologicalComplex.Hom.isoOfComponents (productTotalOneBandTermIso M hneg p)
    (by
      intro n m hnm
      change n + 1 = m at hnm
      subst m
      simpa [productTotalOneBandTermIso, Pi.finiteBandOneCoordinateIso,
        productTotalResolutionColumn, CochainComplex.twoColumnTranslationEmbedding,
        productTotalNatHorizontal, productTotalNatFamily, Category.assoc] using
        (productTotalOneBand_d_column M hneg p n).symm)

/-- The original right one-column band is the translated lower column of the matrix. -/
def productTotalOneBandLowerColumnIso (p : ℕ) :
    productTotalOneBand M hneg (p + 1) ≅
      ((CochainComplex.twoColumnTranslationEmbedding (p : ℤ)).restrictionFunctor C).obj
        (CochainComplex.twoColumnLower (L := productTotalResolutionColumn M (p + 1))) :=
  productTotalOneBandColumnIso M hneg (p + 1) ≪≫
    (by simpa only [Nat.cast_add, Nat.cast_one] using
      translatedLowerColumnIso (productTotalResolutionColumn M (p + 1)) (p : ℤ))

/-- The canonical original interval map projects to the first of the two columns. -/
def productTotalAdjacentBandProjection (p : ℕ) :
    productTotalAdjacentTwoBand M hneg p ⟶ productTotalOneBand M hneg p := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  exact countableProductBandIntervalMap K X χ b a hr p (p + 2) (by omega)
    p (p + 1) (by omega) (le_rfl) (by omega)

/-- The canonical original interval map includes the second column. -/
def productTotalAdjacentBandInclusion (p : ℕ) :
    productTotalOneBand M hneg (p + 1) ⟶ productTotalAdjacentTwoBand M hneg p := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  exact countableProductBandIntervalMap K X χ b a hr (p + 1) (p + 2) (by omega)
    p (p + 2) (by omega) (by omega) (le_rfl)

/-- The canonical interval projection agrees with the original two-column first projection. -/
theorem productTotalAdjacentBandProjection_matrix (p : ℕ) :
    productTotalAdjacentBandProjection M hneg p ≫ (productTotalOneBandColumnIso M hneg p).hom =
      (productTotalAdjacentTwoBandMatrixIso M hneg p).hom ≫
        ((CochainComplex.twoColumnTranslationEmbedding (p : ℤ)).restrictionFunctor C).map
          (CochainComplex.twoColumnFst (productTotalResolutionColumnMap M p)) := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  haveI : Epi (πB p (p + 2)) :=
    (countableProductBandSequence_shortExact K X χ b a hr p (p + 2) (by omega)).epi_g
  rw [← cancel_epi (πB p (p + 2))]
  simp only [Category.assoc, productTotalAdjacentBandProjection,
    countableProductBandIntervalMap_projection, countableProductTailMap_self, Category.id_comp]
  ext n
  simp [HomologicalComplex.comp_f, productTotalOneBandColumnIso, productTotalOneBandTermIso,
    productTotalAdjacentTwoBandMatrixIso, productTotalAdjacentTwoBandColumnTermIso,
    productTotalAdjacentTwoBandTermIso, CochainComplex.twoColumnFst,
    CochainComplex.twoColumnTranslationEmbedding, countableProductBandProjection_f,
    countableProductBandProjectionComponent_π, Category.assoc]

/-- The original interval-inclusion square at the source kernel-tail projection. -/
theorem productTotalAdjacentBandInclusion_projection (p : ℕ) :
    letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
      fun n => productTotalNatHasProduct M hneg n
    πB (p + 1) (p + 2) ≫ productTotalAdjacentBandInclusion M hneg p =
      countableProductTailMap K X χ b a hr p (p + 1) (by omega) ≫ πB p (p + 2) := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  simpa only [productTotalAdjacentBandInclusion] using
    countableProductBandIntervalMap_projection K X χ b a hr (p + 1) (p + 2) (by omega)
      p (p + 2) (by omega) (by omega) (le_rfl)

/-- The right-column inclusion has zero original left product coordinate. -/
theorem productTotalAdjacentBandInclusion_left (p : ℕ) (n : ℤ) :
    (productTotalAdjacentBandInclusion M hneg p).f n ≫ Pi.π _ (Pi.finiteBandTwoLeft p) = 0 := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  haveI : Epi (πB (p + 1) (p + 2)) :=
    (countableProductBandSequence_shortExact K X χ b a hr (p + 1) (p + 2) (by omega)).epi_g
  haveI : Epi ((πB (p + 1) (p + 2)).f n) := by
    change Epi ((eval C (.up ℤ) n).map (πB (p + 1) (p + 2)))
    infer_instance
  have hi := congrArg (fun k => k.f n) (productTotalAdjacentBandInclusion_projection M hneg p)
  have ht := congrArg (fun k => k.f n)
    (countableProductTailMap_ι K X χ b a hr p (p + 1) (by omega))
  have hz := congrArg (fun k => k.f n) (kernel.condition (πP (p + 1)))
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at hi ht hz
  rw [← cancel_epi ((πB (p + 1) (p + 2)).f n)]
  simp only [Category.assoc, comp_zero]
  rw [hi]
  simp only [countableProductBandProjection_f, Category.assoc,
    countableProductBandProjectionComponent_π, Pi.finiteBandTwoLeft]
  change (countableProductTailMap K X χ b a hr p (p + 1) (by omega)).f n ≫
      (kernel.ι (πP p)).f n ≫ (χ n).hom ≫ Pi.π (X n) p = 0
  rw [← Category.assoc, ← Category.assoc, ht]
  simp only [Category.assoc]
  have hp : (kernel.ι (πP (p + 1))).f n ≫ (χ n).hom ≫ Pi.π (X n) p =
      (kernel.ι (πP (p + 1))).f n ≫ (πP (p + 1)).f n ≫
        Pi.π (fun k : Fin (p + 1) => X n k.val) ⟨p, Nat.lt_succ_self p⟩ := by
    simp [countableProductPrefixProjection_f, Category.assoc]
  rw [hp, ← Category.assoc, hz, zero_comp]

/-- The right-column inclusion retains the original right product coordinate. -/
theorem productTotalAdjacentBandInclusion_right (p : ℕ) (n : ℤ) :
    (productTotalAdjacentBandInclusion M hneg p).f n ≫ Pi.π _ (Pi.finiteBandTwoRight p) =
      Pi.π _ (Pi.finiteBandOneIndex (p + 1)) := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  haveI : Epi (πB (p + 1) (p + 2)) :=
    (countableProductBandSequence_shortExact K X χ b a hr (p + 1) (p + 2) (by omega)).epi_g
  haveI : Epi ((πB (p + 1) (p + 2)).f n) := by
    change Epi ((eval C (.up ℤ) n).map (πB (p + 1) (p + 2)))
    infer_instance
  have hi := congrArg (fun k => k.f n) (productTotalAdjacentBandInclusion_projection M hneg p)
  have ht := congrArg (fun k => k.f n)
    (countableProductTailMap_ι K X χ b a hr p (p + 1) (by omega))
  simp only [HomologicalComplex.comp_f] at hi ht
  rw [← cancel_epi ((πB (p + 1) (p + 2)).f n)]
  simp only [Category.assoc]
  rw [hi]
  simpa [countableProductBandProjection_f, countableProductBandProjectionComponent_π,
    Pi.finiteBandTwoRight, Pi.finiteBandOneIndex, Category.assoc] using congrArg
      (fun k => k ≫ (χ n).hom ≫ Pi.π (X n) (p + 1)) ht

/-- The canonical interval inclusion agrees with the original matrix lower-column inclusion. -/
theorem productTotalAdjacentBandInclusion_matrix (p : ℕ) :
    productTotalAdjacentBandInclusion M hneg p ≫
        (productTotalAdjacentTwoBandMatrixIso M hneg p).hom =
      (productTotalOneBandLowerColumnIso M hneg p).hom ≫
        ((CochainComplex.twoColumnTranslationEmbedding (p : ℤ)).restrictionFunctor C).map
          (CochainComplex.twoColumnInr (productTotalResolutionColumnMap M p)) := by
  ext n
  apply biprod.hom_ext
  · simpa [productTotalAdjacentTwoBandMatrixIso, productTotalAdjacentTwoBandColumnTermIso,
      productTotalAdjacentTwoBandTermIso, productTotalOneBandLowerColumnIso,
      productTotalOneBandColumnIso, translatedLowerColumnIso, CochainComplex.twoColumnInr,
      CochainComplex.twoColumnTranslationEmbedding, Category.assoc] using
      productTotalAdjacentBandInclusion_left M hneg p n
  · let L := productTotalResolutionColumn M (p + 1)
    have hi : n - ((p + 1 : ℕ) : ℤ) = n - (p : ℤ) - 1 := by omega
    simpa [productTotalAdjacentTwoBandMatrixIso, productTotalAdjacentTwoBandColumnTermIso,
      productTotalAdjacentTwoBandTermIso, productTotalOneBandLowerColumnIso,
      productTotalOneBandColumnIso, productTotalOneBandTermIso, translatedLowerColumnIso,
      CochainComplex.twoColumnInr, CochainComplex.twoColumnTranslationEmbedding,
      productTotalNatFamily, Nat.cast_add, Nat.cast_one, sub_sub, Category.assoc] using
      congrArg (fun k => k ≫ (L.XIsoOfEq hi).hom)
        (productTotalAdjacentBandInclusion_right M hneg p n)

/-- The two original interval maps compose to zero. -/
theorem productTotalAdjacentBandInclusion_projection_zero (p : ℕ) :
    productTotalAdjacentBandInclusion M hneg p ≫
      productTotalAdjacentBandProjection M hneg p = 0 := by
  apply (cancel_mono (productTotalOneBandColumnIso M hneg p).hom).1
  simp only [Category.assoc, zero_comp]
  rw [productTotalAdjacentBandProjection_matrix]
  rw [← Category.assoc, productTotalAdjacentBandInclusion_matrix]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [(CochainComplex.twoColumnShortComplex (productTotalResolutionColumnMap M p)).zero,
    Functor.map_zero, comp_zero]

/-- The canonical three-band short complex uses the original one-column interval maps. -/
def productTotalAdjacentBandShortComplex (p : ℕ) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (productTotalAdjacentBandInclusion M hneg p)
    (productTotalAdjacentBandProjection M hneg p)
    (productTotalAdjacentBandInclusion_projection_zero M hneg p)

/-- The original canonical three-band short complex is the translated explicit matrix sequence. -/
def productTotalAdjacentBandShortComplexIso (p : ℕ) :
    productTotalAdjacentBandShortComplex M hneg p ≅
      (CochainComplex.twoColumnShortComplex (productTotalResolutionColumnMap M p)).map
        ((CochainComplex.twoColumnTranslationEmbedding (p : ℤ)).restrictionFunctor C) :=
  ShortComplex.isoMk (productTotalOneBandLowerColumnIso M hneg p)
    (productTotalAdjacentTwoBandMatrixIso M hneg p) (productTotalOneBandColumnIso M hneg p)
    (productTotalAdjacentBandInclusion_matrix M hneg p).symm
    (productTotalAdjacentBandProjection_matrix M hneg p).symm

/-- The original canonical three-band complex is short exact by the actual matrix splittings. -/
theorem productTotalAdjacentBandShortComplex_shortExact (p : ℕ) :
    (productTotalAdjacentBandShortComplex M hneg p).ShortExact := by
  apply (ShortComplex.shortExact_iff_of_iso
    (productTotalAdjacentBandShortComplexIso M hneg p)).2
  apply shortExact_of_degreewise_shortExact
  intro n
  change ((CochainComplex.twoColumnShortComplex (productTotalResolutionColumnMap M p)).map
    (eval C (.up ℤ) (n - (p : ℤ)))).ShortExact
  exact (CochainComplex.twoColumnDegreewiseSplitting (productTotalResolutionColumnMap M p)
    (n - (p : ℤ))).shortExact

end HomologicalComplex₂
