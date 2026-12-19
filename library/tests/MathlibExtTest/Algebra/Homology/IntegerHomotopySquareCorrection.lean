/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopySquareMap
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Zero endpoint maps with a nonzero integer homotopy correction

All objects of the displayed integer complex are ℤ and all differentials
are zero. Both arrows and both endpoint maps of its square are zero.
A degree-raising homotopy with scalar r on adjacent degrees is nevertheless
part of the square data. Its cofiber map has the scalar r as the reader
from the shifted source input to the unshifted target output.

For r = 2 this reader is nonzero. The chosen cofiber map therefore differs
from zero even though all endpoint maps vanish. This tests the specified
homotopy correction itself.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits HomologicalComplex

namespace MathlibExtTest.IntegerHomotopySquareCorrection

abbrev integerModule := ModuleCat.of ℤ ℤ

/-- Integer multiplication by r, as a morphism of integer modules. -/
def integerScalarMap (r : ℤ) : integerModule ⟶ integerModule :=
  ModuleCat.ofHom (r • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

@[simp]
lemma integerScalarMap_apply_one (r : ℤ) :
    (integerScalarMap r).hom 1 = r := by
  change (r • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) 1 = r
  simp

/-- A nonzero integer scalar gives a nonzero morphism of modules. -/
lemma integerScalarMap_ne_zero (r : ℤ) (hr : r ≠ 0) :
    integerScalarMap r ≠ 0 := by
  intro h
  have e := congrArg (fun f : integerModule ⟶ integerModule => f.hom 1) h
  have : r = 0 := by
    simpa only [integerScalarMap_apply_one, ModuleCat.hom_zero,
      LinearMap.zero_apply] using e
  exact hr this

/-- The constant integer complex with zero differentials. -/
def integerZeroComplex : ChainComplex (ModuleCat ℤ) ℤ :=
  ChainComplex.of (fun _ => integerModule) (fun _ => 0) (by
    intro i
    simp only [zero_comp])

@[simp]
lemma integerZeroComplex_d (i j : ℤ) : integerZeroComplex.d i j = 0 := by
  simp [integerZeroComplex, ChainComplex.of.d]

/-- The zero chain map used for both arrows of the square. -/
def integerZeroArrow : integerZeroComplex ⟶ integerZeroComplex := 0

/-- Multiplication by r on the degree-raising adjacent homotopy components.
The zero differentials prove the chain homotopy equation. -/
def integerScalarSquare (r : ℤ) :
    Homotopy
      (integerZeroArrow ≫ (0 : integerZeroComplex ⟶ integerZeroComplex))
      ((0 : integerZeroComplex ⟶ integerZeroComplex) ≫ integerZeroArrow) where
  hom i j := if (ComplexShape.down ℤ).Rel j i then integerScalarMap r else 0
  zero i j h := if_neg h
  comm i := by
    simp only [integerZeroArrow, HomologicalComplex.comp_f,
      HomologicalComplex.zero_f, zero_comp, HomologicalComplex.dNext,
      HomologicalComplex.prevD, AddMonoidHom.mk'_apply,
      integerZeroComplex_d, comp_zero, zero_add]

@[simp]
lemma integerScalarSquare_hom_zero_one (r : ℤ) :
    (integerScalarSquare r).hom 0 1 = integerScalarMap r := by
  simp only [integerScalarSquare, if_pos (show (ComplexShape.down ℤ).Rel 1 0 by
    decide)]

/-- Every integer degree has a predecessor for the native cofiber null homotopy. -/
def integerPredecessor : ∀ j : ℤ, ∃ i, (ComplexShape.down ℤ).Rel i j :=
  fun j => ⟨j + 1, rfl⟩

/-- The cofiber map from the scalar square, with both endpoint maps equal to zero. -/
def integerCorrectionMap (r : ℤ) :
    homotopyCofiber integerZeroArrow ⟶ homotopyCofiber integerZeroArrow :=
  homotopyCofiber.homotopySquareMap integerZeroArrow integerZeroArrow
    integerPredecessor 0 0 (integerScalarSquare r)

/-- The shifted-input/unshifted-output reader is exactly multiplication by r. -/
@[simp]
lemma integerCorrectionMap_reader (r : ℤ) :
    homotopyCofiber.inlX integerZeroArrow 0 1 (by decide) ≫
        (integerCorrectionMap r).f 1 ≫ homotopyCofiber.sndX integerZeroArrow 1 =
      integerScalarMap r := by
  simpa only [integerCorrectionMap, integerScalarSquare_hom_zero_one] using
    (homotopyCofiber.inlX_homotopySquareMap_f_sndX
      integerZeroArrow integerZeroArrow integerPredecessor
      (0 : integerZeroComplex ⟶ integerZeroComplex) 0
      (integerScalarSquare r) 0 1 (by decide))

/-- A nonzero scalar homotopy correction gives a nonzero cofiber map despite
the two zero endpoint maps. -/
lemma integerCorrectionMap_ne_zero (r : ℤ) (hr : r ≠ 0) :
    integerCorrectionMap r ≠ 0 := by
  intro h
  have hs : integerScalarMap r = 0 := by
    calc
      integerScalarMap r =
          homotopyCofiber.inlX integerZeroArrow 0 1 (by decide) ≫
            (integerCorrectionMap r).f 1 ≫
              homotopyCofiber.sndX integerZeroArrow 1 :=
        (integerCorrectionMap_reader r).symm
      _ = 0 := by
        rw [h]
        simp only [HomologicalComplex.zero_f, comp_zero, zero_comp]
  exact integerScalarMap_ne_zero r hr hs

/-- The concrete square with zero endpoint maps and scalar-two homotopy has
a nonzero cofiber map and a reader whose value at 1 is 2. -/
theorem zero_endpoints_nonzero_correction :
    integerCorrectionMap 2 ≠ 0 ∧
      ((integerScalarSquare 2).hom 0 1).hom 1 = 2 := by
  exact ⟨integerCorrectionMap_ne_zero 2 (by decide), by
    rw [integerScalarSquare_hom_zero_one, integerScalarMap_apply_one]⟩

end MathlibExtTest.IntegerHomotopySquareCorrection
