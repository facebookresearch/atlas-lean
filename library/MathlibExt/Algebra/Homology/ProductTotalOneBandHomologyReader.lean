/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalColumnPhaseBoundary
public import MathlibExt.Algebra.Homology.ProductTotalFinitePrefixLastRow
import Mathlib.Tactic

/-! # Original one-column homology readers and their connecting maps -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "A" p => productTotalOneBand M hneg p
local notation "L" p => productTotalOriginalColumn M p
local notation "φ" p => productTotalNativeBandColumnShiftIso M hneg p

/-- Homology of the original one-column band in degree `n` reads degree `q=n-p`
of its original column, using the native phase-corrected column and shift isomorphisms. -/
def productTotalOneBandOriginalHomologyIso (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (A p).homology n ≅ (L p).homology q :=
  (homologyFunctor C (.up ℤ) n).mapIso (φ p) ≪≫
    (CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) n q (by omega)).app (L p)

/-- The reader retains the original cycle chart. -/
theorem productTotalOneBandOriginalHomologyIso_homologyπ
    (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (A p).homologyπ n ≫ (productTotalOneBandOriginalHomologyIso M hneg p n q hn).hom =
      (productTotalOneBandColumnCyclesIso M hneg p n q hn).hom ≫ (L p).homologyπ q := by
  simpa only [productTotalOneBandOriginalHomologyIso, Iso.trans_hom, Functor.mapIso_hom] using
    productTotalOneBandColumnCyclesIso_homologyπ M hneg p n q hn

/-- The actual adjacent boundary becomes the original resolution-direction homology map.
The adjacent phases cancel the original vertical sign, leaving integer unit `1`. -/
theorem productTotalOneBandOriginalHomologyIso_δ
    (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (productTotalAdjacentBandShortComplex_shortExact M hneg p).δ n (n + 1) (by rfl) ≫
        (productTotalOneBandOriginalHomologyIso M hneg (p + 1) (n + 1) q (by omega)).hom =
      (productTotalOneBandOriginalHomologyIso M hneg p n q hn).hom ≫
        homologyMap (productTotalResolutionColumnMap M p) q := by
  apply (cancel_epi ((A p).homologyπ n)).1
  simpa only [productTotalOneBandOriginalHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc] using productTotalAdjacentBandBoundary_originalHomology M hneg p n q hn

/-- The canonical last-row map followed by the actual finite-prefix boundary has the
same original resolution-direction homology reader. -/
theorem productTotalOneBandOriginalHomologyIso_lastRow_boundary
    (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    homologyMap (productTotalFinitePrefixLastRow M hneg p) n ≫
        productTotalFinitePrefixBoundary M hneg p n ≫
        (productTotalOneBandOriginalHomologyIso M hneg (p + 1) (n + 1) q (by omega)).hom =
      (productTotalOneBandOriginalHomologyIso M hneg p n q hn).hom ≫
        homologyMap (productTotalResolutionColumnMap M p) q := by
  rw [← Category.assoc, productTotalFinitePrefixLastRow_boundary]
  exact productTotalOneBandOriginalHomologyIso_δ M hneg p n q hn

/-- At cutoff zero the reader is homology of the actual unshifted zero-column map. -/
theorem productTotalOneBandOriginalHomologyIso_zero_hom (n : ℤ) :
    (productTotalOneBandOriginalHomologyIso M hneg 0 n n (by omega)).hom =
      homologyMap ((φ 0).hom ≫
        (shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app (L 0)) n := by
  simpa only [productTotalOneBandOriginalHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    Nat.cast_zero, neg_zero, CochainComplex.ShiftSequence.shiftIso_hom_app,
    CochainComplex.shiftShortComplexFunctorIso_zero_add_hom_app, homologyMap_comp]

/-- The unshifted zero-column map retains the original zero product coordinate. -/
theorem productTotalOneBandOriginalHomologyIso_zero_component (n : ℤ) :
    ((φ 0).hom ≫ (shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app (L 0)).f n =
      (productTotalOneBandTermIso M hneg 0 n).hom ≫
        ((L 0).XIsoOfEq (show n - (0 : ℤ) = n by omega)).hom := by
  simp [HomologicalComplex.comp_f, productTotalNativeBandColumnShiftIso_hom_f,
    productTotalBandColumnComponentIso, CochainComplex.shiftFunctorZero_hom_app_f,
    CochainComplex.shiftFunctorObjXIso, productTotalOneBandTermIso,
    Pi.finiteBandOneCoordinateIso, productUniqueIso_hom, productTotalAdjacentBandIndex,
    sub_eq_add_neg, Category.assoc]

end HomologicalComplex₂
