/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.ProductTotalUnboundedZModSix
public import MathlibExt.Algebra.Homology.ProductTotalTailColumnReader
public meta import Mathlib.Tactic

/-!
# Two nonzero differentials in an unbounded residue product total

The original alternating vertical resolution is repeated in every integer first
degree. Horizontal scalar maps alternate between three and two. Their adjacent
composites vanish, and they are actual morphisms of the vertical complexes.
The resulting native bicomplex has nonzero differentials in both directions
and no upper support bound in the second coordinate.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.ProductTotalMixedZModSix

open ProductTotalUnboundedZModSix

/-- Even first indices use three and odd first indices use two. -/
def horizontalCoefficient (p : ℤ) : ℕ := if p % 2 = 0 then 3 else 2

theorem horizontalCoefficient_adjacent (p q : ℤ) (hpq : q + 1 = p) :
    horizontalCoefficient p * horizontalCoefficient q = 6 := by
  subst p
  by_cases hq : q % 2 = 0
  · have hp : (q + 1) % 2 ≠ 0 := by omega
    norm_num [horizontalCoefficient, hq, hp]
  · have hp : (q + 1) % 2 = 0 := by omega
    norm_num [horizontalCoefficient, hq, hp]

/-- Every original vertical term, including its negative zero terms, is killed by six. -/
theorem resolutionInt_six_identity : (6 : ℕ) • 𝟙 resolutionInt = 0 := by
  apply HomologicalComplex.hom_ext
  intro q
  change (6 : ℕ) • 𝟙 (resolutionInt.X q) = 0
  by_cases hq : 0 ≤ q
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = (r : ℤ) :=
      ⟨q.toNat, (Int.toNat_of_nonneg hq).symm⟩
    let e := resolutionCellIso r
    apply (cancel_mono e.hom).mp
    have hA : (6 : ℕ) • 𝟙 A = 0 := residueMap_six
    have h : e.hom ≫ ((6 : ℕ) • 𝟙 A) = 0 := by rw [hA, comp_zero]
    simpa only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id, zero_comp] using h
  · exact (resolutionInt_negative q (lt_of_not_ge hq)).eq_zero_of_src _

/-- Opposite variance retains the actual six-torsion vertical identity. -/
theorem opResolution_six_identity : (6 : ℕ) • 𝟙 opResolution = 0 := by
  have h := congrArg (fun f => (CategoryTheory.opHom resolutionInt resolutionInt) f)
    resolutionInt_six_identity
  have ho : (6 : ℕ) • 𝟙 (Opposite.op resolutionInt) = 0 := by
    simpa only [map_nsmul, map_zero] using h
  let F := HomologicalComplex.opFunctor C (ComplexShape.up ℤ)
  have hF := congrArg (fun f : Opposite.op resolutionInt ⟶ Opposite.op resolutionInt => F.map f) ho
  simpa only [Functor.map_nsmul, Functor.map_id, Functor.map_zero] using hF

/-- The horizontal maps are scalar morphisms of the actual alternating vertical row. -/
def mixedGrid : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ) where
  X _ := opResolution
  d p q := if q + 1 = p then horizontalCoefficient p • 𝟙 opResolution else 0
  shape p q hpq := by
    exact if_neg (show ¬ q + 1 = p from hpq)
  d_comp_d' p q r hpq hqr := by
    have hp : q + 1 = p := hpq
    have hq : r + 1 = q := hqr
    change (if q + 1 = p then horizontalCoefficient p • 𝟙 opResolution else 0) ≫
      (if r + 1 = q then horizontalCoefficient q • 𝟙 opResolution else 0) = 0
    rw [if_pos hp, if_pos hq]
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, smul_smul]
    rw [horizontalCoefficient_adjacent p q hp, opResolution_six_identity]

theorem mixedGrid_d (p : ℤ) :
    mixedGrid.d p (p - 1) = horizontalCoefficient p • 𝟙 opResolution := by
  simp only [mixedGrid, if_pos (show p - 1 + 1 = p by omega)]

/-- The original negative SECOND-coordinate support is retained. -/
theorem mixedGrid_negative_second (p q : ℤ) (hq : q < 0) :
    IsZero ((mixedGrid.X p).X q) := grid_negative_second p q hq

/-- Every nonnegative second coordinate is the actual nonzero residue module. -/
theorem mixedGrid_second_nonzero (p : ℤ) (r : ℕ) :
    ¬ IsZero ((mixedGrid.X p).X (r : ℤ)) := by
  intro h
  have hA : IsZero A := (Iso.isZero_iff (resolutionCellIso r)).mp h.unop
  letI : Subsingleton A := ModuleCat.subsingleton_of_isZero hA
  exact (by decide : (0 : R) ≠ 1) (Subsingleton.elim _ _)

theorem mixedGrid_no_upper_second_bound :
    ¬ ∃ b : ℤ, ∀ p q : ℤ, b ≤ q → IsZero ((mixedGrid.X p).X q) := by
  rintro ⟨b, hb⟩
  exact mixedGrid_second_nonzero 0 b.toNat (hb 0 (b.toNat : ℤ) (by omega))

/-- Native total existence comes from the actual diagonal coproducts
in the opposite module category. -/
instance mixedGrid_hasTotal : mixedGrid.HasTotal (.down ℤ) := by
  change ∀ n : ℤ, HasCoproduct
    (mixedGrid.toGradedObject.mapObjFun (ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ)) n)
  intro n
  infer_instance

/-- The new horizontal maps retain the same original graded cells. -/
theorem mixedGrid_graded : mixedGrid.toGradedObject = grid.toGradedObject := rfl

/-- The actual total is unopped; no total comparison is supplied as an input. -/
abbrev mixedTotal : CochainComplex C ℤ := (mixedGrid.total (.down ℤ)).unop

def horizontalTotal (n : ℤ) : mixedTotal.X n ⟶ mixedTotal.X (n + 1) :=
  (mixedGrid.D₁ (.down ℤ) (n + 1) n).unop

def verticalTotal (n : ℤ) : mixedTotal.X n ⟶ mixedTotal.X (n + 1) :=
  (mixedGrid.D₂ (.down ℤ) (n + 1) n).unop

theorem mixedTotal_d (n : ℤ) :
    mixedTotal.d n (n + 1) = horizontalTotal n + verticalTotal n := by
  change (mixedGrid.D₁ (.down ℤ) (n + 1) n +
    mixedGrid.D₂ (.down ℤ) (n + 1) n).unop = _
  simp only [CategoryTheory.unop_add, horizontalTotal, verticalTotal]

/-- The signed total pieces anticommute by the native bicomplex total law. -/
theorem mixedTotal_anticommute (n : ℤ) :
    horizontalTotal n ≫ verticalTotal (n + 1) =
      -(verticalTotal n ≫ horizontalTotal (n + 1)) := by
  have h := mixedGrid.D₂_D₁ (.down ℤ) ((n + 1) + 1) (n + 1) n
  simpa only [horizontalTotal, verticalTotal, CategoryTheory.unop_comp,
    CategoryTheory.unop_neg, Preadditive.comp_neg] using congrArg Quiver.Hom.unop h

theorem mixedTotal_d_squared (n : ℤ) :
    mixedTotal.d n (n + 1) ≫ mixedTotal.d (n + 1) ((n + 1) + 1) = 0 :=
  mixedTotal.d_comp_d n (n + 1) ((n + 1) + 1)

/-- The original nonnegative total cell is the actual extended residue term. -/
def mixedCellIso (n : ℤ) (r : ℕ) : productTotalNatFamily mixedGrid n r ≅ A :=
  ProductTotalUnboundedZModSix.cellIso n r

/-- The same graded total reuses the original native product-fan input, without a decoder. -/
def originalBasis (n : ℤ) (r : ℕ) : A ⟶ mixedTotal.X n :=
  ProductTotalUnboundedZModSix.basisMap n r

@[reassoc (attr := simp)]
theorem originalBasis_projection (n : ℤ) (r s : ℕ) :
    originalBasis n r ≫ productTotalNatProjection mixedGrid n s =
      if s = r then (mixedCellIso n s).inv else 0 :=
  ProductTotalUnboundedZModSix.basisMap_projection n r s

/-- The reader is the original unop total projection and its actual cell chart. -/
def originalReader (n : ℤ) (r : ℕ) : mixedTotal.X n ⟶ A :=
  productTotalNatProjection mixedGrid n r ≫ (mixedCellIso n r).hom

@[reassoc]
theorem originalBasis_reader (n : ℤ) (r s : ℕ) :
    originalBasis n r ≫ originalReader n s = if s = r then 𝟙 A else 0 := by
  rw [originalReader, ← Category.assoc, originalBasis_projection]
  by_cases hs : s = r
  · simp only [if_pos hs, Iso.inv_hom_id]
  · simp only [if_neg hs, zero_comp]

def basisElement (n : ℤ) (r : ℕ) : mixedTotal.X n := originalBasis n r (1 : R)

theorem basisElement_reader (n : ℤ) (r s : ℕ) :
    originalReader n s (basisElement n r) = if s = r then 1 else 0 := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) (originalBasis_reader n r s)
  by_cases hs : s = r
  · simpa only [basisElement, if_pos hs] using h
  · simpa only [basisElement, if_neg hs] using h

/-- Opposite morphisms retain the actual natural scalar identity. -/
theorem unop_nat_identity (X : C) (n : ℕ) :
    (n • 𝟙 (Opposite.op X)).unop = n • 𝟙 X := by
  simpa using map_nsmul (CategoryTheory.unopHom (Opposite.op X) (Opposite.op X))
    (𝟙 (Opposite.op X)) n

/-- The original horizontal total-cell coefficient is the prescribed first-index scalar. -/
theorem horizontalCell_scalar (n : ℤ) (r : ℕ) :
    (mixedCellIso n r).inv ≫ productTotalNatHorizontal mixedGrid n r ≫
        (mixedCellIso (n + 1) r).hom = residueMap (horizontalCoefficient (n + 1 - (r : ℤ))) := by
  have hp : n - (r : ℤ) + 1 = n + 1 - (r : ℤ) := by omega
  simp only [productTotalNatHorizontal, mixedGrid, if_pos hp,
    HomologicalComplex.nsmul_f_apply, mixedCellIso, ProductTotalUnboundedZModSix.cellIso,
    unop_nat_identity,
    residueMap, Category.assoc, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Iso.inv_hom_id]

theorem horizontalCell_three :
    (mixedCellIso 2 1).inv ≫ productTotalNatHorizontal mixedGrid 2 1 ≫
        (mixedCellIso 3 1).hom = residueMap 3 := by
  simpa only [show horizontalCoefficient (2 + 1 - (1 : ℤ)) = 3 from by decide] using
    horizontalCell_scalar 2 1

/-- The original first-coordinate sign at the next vertical step is negative one. -/
theorem verticalCell_negative_two :
    (mixedCellIso 2 1).inv ≫ productTotalNatVertical mixedGrid 2 1 ≫
        (mixedCellIso 3 2).hom = -residueMap 2 := by
  have h : (mixedCellIso 2 1).inv ≫ productTotalNatVertical mixedGrid 2 1 ≫
      (mixedCellIso 3 2).hom = (1 : ℤ).negOnePow • resolutionDifferential 1 :=
    ProductTotalUnboundedZModSix.vertical_transport 2 1
  simp only [Int.negOnePow_one, resolutionDifferential,
    if_neg (by decide : (1 : ℕ) % 2 ≠ 0)] at h
  change (mixedCellIso 2 1).inv ≫ productTotalNatVertical mixedGrid 2 1 ≫
      (mixedCellIso 3 2).hom = (-1 : ℤ) • residueMap 2 at h
  simpa only [neg_one_smul] using h

/-- A genuine original total input reads the nonzero horizontal contribution three. -/
theorem original_horizontal_read :
    originalBasis 2 1 ≫ mixedTotal.d 2 3 ≫ originalReader 3 1 = residueMap 3 := by
  have h := congrArg (fun f => originalBasis 2 1 ≫ f ≫ (mixedCellIso 3 1).hom)
    (productTotalNatProjection_d_succ mixedGrid 2 0)
  simpa only [originalReader, Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
    originalBasis_projection, originalBasis_projection_assoc,
    if_pos rfl, if_neg (by decide : (0 : ℕ) ≠ 1), zero_comp, add_zero,
    horizontalCell_three] using h

/-- The same original total input reads negative two in its signed vertical coordinate. -/
theorem original_vertical_read :
    originalBasis 2 1 ≫ mixedTotal.d 2 3 ≫ originalReader 3 2 = -residueMap 2 := by
  have h := congrArg (fun f => originalBasis 2 1 ≫ f ≫ (mixedCellIso 3 2).hom)
    (productTotalNatProjection_d_succ mixedGrid 2 1)
  simpa only [originalReader, Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
    originalBasis_projection, originalBasis_projection_assoc,
    if_pos rfl, if_neg (by decide : (2 : ℕ) ≠ 1), zero_comp, zero_add,
    verticalCell_negative_two] using h

theorem horizontal_value_three :
    originalReader 3 1 (mixedTotal.d 2 3 (basisElement 2 1)) = (3 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) original_horizontal_read
  simpa only [basisElement, residueMap_apply, nsmul_eq_mul, mul_one] using h

theorem vertical_value_four :
    originalReader 3 2 (mixedTotal.d 2 3 (basisElement 2 1)) = (4 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) original_vertical_read
  change originalReader 3 2 (mixedTotal.d 2 3 (basisElement 2 1)) = -residueMap 2 (1 : R) at h
  rw [residueMap_apply] at h
  norm_num [nsmul_eq_mul] at h
  exact h

theorem vertical_wrong_sign_control :
    originalReader 3 2 (mixedTotal.d 2 3 (basisElement 2 1)) ≠ (2 : R) := by
  rw [vertical_value_four]
  decide

theorem mixedTotal_d_nonzero : mixedTotal.d 2 3 ≠ 0 := by
  intro h
  have hv := vertical_value_four
  rw [h] at hv
  change originalReader 3 2 (0 : mixedTotal.X 3) = (4 : R) at hv
  rw [map_zero] at hv
  exact (by decide : (0 : R) ≠ 4) hv

/-- The original horizontal bicomplex map is itself nonzero at a positive second degree. -/
theorem mixedGrid_horizontal_nonzero : (mixedGrid.d 2 1).f (1 : ℤ) ≠ 0 := by
  intro hz
  have hh := horizontalCell_three
  simp only [productTotalNatHorizontal] at hh
  rw [hz, CategoryTheory.unop_zero, comp_zero, zero_comp] at hh
  have he := congrArg (fun f : A ⟶ A => f (1 : R)) hh
  change (0 : R) = residueMap 3 (1 : R) at he
  rw [residueMap_apply] at he
  norm_num [nsmul_eq_mul] at he

/-- The original vertical bicomplex map is nonzero; its signed total readout is not fabricated. -/
theorem mixedGrid_vertical_nonzero : (mixedGrid.X 1).d (2 : ℤ) (1 : ℤ) ≠ 0 := by
  intro hz
  have hh := verticalCell_negative_two
  simp only [productTotalNatVertical, hz, smul_zero, CategoryTheory.unop_zero,
    zero_comp, comp_zero] at hh
  have he := congrArg (fun f : A ⟶ A => f (1 : R)) hh
  change (0 : R) = -residueMap 2 (1 : R) at he
  rw [residueMap_apply] at he
  norm_num [nsmul_eq_mul] at he

/-- The two original bicomplex directions commute because the horizontal arrows
are actual morphisms of the vertical complexes. -/
theorem mixedGrid_square (p q : ℤ) :
    (mixedGrid.d (p + 1) p).f (q + 1) ≫ (mixedGrid.X p).d (q + 1) q =
      (mixedGrid.X (p + 1)).d (q + 1) q ≫ (mixedGrid.d (p + 1) p).f q :=
  (mixedGrid.d (p + 1) p).comm (q + 1) q

abbrev mixedAdjacentBand : CochainComplex C ℤ :=
  productTotalNativeBand mixedGrid mixedGrid_negative_second 1 2

/-- The actual adjacent-band chain comparison uses the native integer column shift. -/
def mixedColumnShiftIso : mixedAdjacentBand ≅ (productTotalOriginalColumn mixedGrid 1)⟦(-1 : ℤ)⟧ :=
  productTotalNativeBandColumnShiftIso mixedGrid mixedGrid_negative_second 1

/-- Its component in total degree 1+q retains the original phase 1 times q. -/
theorem mixedColumnShiftIso_phase (q : ℤ) :
    mixedColumnShiftIso.hom.f (1 + q) = q.negOnePow •
      (productTotalBandColumnComponentIso mixedGrid mixedGrid_negative_second 1 (1 + q)).hom := by
  simpa only [Nat.cast_one, one_mul] using
    productTotalNativeBandColumnShiftIso_hom_f_totalDegree mixedGrid mixedGrid_negative_second 1 q

def mixedBandCellIso : mixedAdjacentBand.X 0 ≅ productTotalNatFamily mixedGrid 0 1 :=
  productUniqueIso
    (fun k : Pi.finiteBandIndex 1 2 => productTotalNatFamily mixedGrid 0 k.1.val)

/-- The original singleton-band coordinate is inserted before its shifted reader. -/
def mixedBandBasisMap : A ⟶ mixedAdjacentBand.X 0 :=
  (mixedCellIso 0 1).inv ≫ mixedBandCellIso.inv

/-- The mixed band input uses the actual original residue coordinate. -/
def mixedPhaseInput : mixedAdjacentBand.X 0 :=
  mixedBandBasisMap (1 : R)

def mixedPhaseReader : mixedAdjacentBand.X 0 ⟶ A :=
  mixedColumnShiftIso.hom.f 0 ≫
    (CochainComplex.shiftFunctorObjXIso (productTotalOriginalColumn mixedGrid 1)
      (-1) 0 (-1) rfl).hom ≫ (resolutionCellIso 1).hom

/-- The actual chain reader has the original negative phase at first degree minus one. -/
theorem mixedPhaseMap :
    mixedBandBasisMap ≫ mixedPhaseReader = (-1 : ℤ) • 𝟙 A := by
  simp only [mixedBandBasisMap, mixedPhaseReader, mixedColumnShiftIso,
    productTotalNativeBandColumnShiftIso_hom_f,
    productTotalBandColumnPhaseComponentIso, productTotalBandColumnComponentIso,
    mixedBandCellIso, Iso.trans_hom, Iso.symm_hom, Linear.comp_units_smul,
    Linear.units_smul_comp, Category.assoc, Iso.inv_hom_id_assoc,
    mixedCellIso, ProductTotalUnboundedZModSix.cellIso, Iso.inv_hom_id,
    Category.comp_id, zero_sub, Int.negOnePow_neg, Int.negOnePow_one, mul_one]
  rfl

theorem mixedPhaseInput_read : mixedPhaseReader mixedPhaseInput = (5 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) mixedPhaseMap
  change mixedPhaseReader mixedPhaseInput = (-1 : ℤ) • (1 : R) at h
  norm_num [zsmul_eq_mul] at h
  exact h

/-- This is the actual chain comparison for the nonzero horizontal column,
including the shift sign between successive total degrees. -/
theorem mixedColumnShiftIso_comm :
    mixedColumnShiftIso.hom.f 1 ≫ ((productTotalOriginalColumn mixedGrid 1)⟦(-1 : ℤ)⟧).d 1 2 =
      mixedAdjacentBand.d 1 2 ≫ mixedColumnShiftIso.hom.f 2 :=
  mixedColumnShiftIso.hom.comm 1 2

end MathlibExtTest.ProductTotalMixedZModSix
