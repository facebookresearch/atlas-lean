/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExtTest.Algebra.Homology.CochainTwoColumnIntMatrixClient
public import MathlibExt.Algebra.Homology.ExactFunctorConnecting
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Tactic

/-!
# The nonzero two-column boundary under an exact functor

The actual forgetful functor from integer modules to abelian groups preserves
finite limits and colimits. Its canonical homology comparisons identify the
native connecting map of the image short exact sequence with the original
integer matrix boundary. The transported third-axis class still reads `-3`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.TwoColumnIntMatrixClient.ExactFunctorTransport

abbrev coefficientFunctor : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _

def imageSequence : ShortComplex (CochainComplex AddCommGrpCat ℤ) :=
  (twoColumnShortComplex matrixMap).map (coefficientFunctor.mapHomologicalComplex (.up ℤ))

def imageShortExact : imageSequence.ShortExact :=
  (twoColumnShortComplex_shortExact matrixMap).map_of_exact
    (coefficientFunctor.mapHomologicalComplex (.up ℤ))

def upperComparison :
    imageSequence.X₃.homology 1 ≅ coefficientFunctor.obj (matrixComplex.homology 1) :=
  (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 1 coefficientFunctor).app matrixComplex

def lowerComparison : imageSequence.X₁.homology 2 ≅ coefficientFunctor.obj (lower.homology 2) :=
  (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 2 coefficientFunctor).app lower

def imageConnecting : imageSequence.X₃.homology 1 ⟶ imageSequence.X₁.homology 2 :=
  imageShortExact.δ 1 2 (by rfl)

def imageUpperClass : coefficientFunctor.obj I ⟶ imageSequence.X₃.homology 1 :=
  coefficientFunctor.map upperClass ≫ upperComparison.inv

def imageRead : imageSequence.X₁.homology 2 ⟶ coefficientFunctor.obj I :=
  lowerComparison.hom ≫ coefficientFunctor.map lowerHomologyRead

/-- The canonical homology comparisons preserve the original native connecting map. -/
theorem transported_delta :
    upperComparison.inv ≫ imageConnecting ≫ lowerComparison.hom =
      coefficientFunctor.map connecting := by
  simpa only [upperComparison, lowerComparison, imageConnecting, imageShortExact,
    imageSequence, connecting, twoColumnShortComplex] using
      (twoColumnShortComplex_shortExact matrixMap).delta_mapFunctor
        coefficientFunctor 1 2 (by rfl)

/-- The image's native boundary is read through its actual canonical homology comparisons. -/
theorem coefficient_detector : imageUpperClass ≫ imageConnecting ≫ imageRead =
    coefficientFunctor.map (upperClass ≫ connecting ≫ lowerHomologyRead) := by
  calc
    _ = coefficientFunctor.map upperClass ≫
        (upperComparison.inv ≫ imageConnecting ≫ lowerComparison.hom) ≫
          coefficientFunctor.map lowerHomologyRead := by
      simp only [imageUpperClass, imageRead, Category.assoc]
    _ = coefficientFunctor.map upperClass ≫ coefficientFunctor.map connecting ≫
        coefficientFunctor.map lowerHomologyRead := by rw [transported_delta]
    _ = _ := by simp only [coefficientFunctor.map_comp]

theorem coefficient_read (z : ℤ) :
    (imageUpperClass ≫ imageConnecting ≫ imageRead) z = -3 * z := by
  rw [coefficient_detector]
  change (upperClass ≫ connecting ≫ lowerHomologyRead) z = -3 * z
  exact connecting_read z

theorem coefficient_read_one :
    (imageUpperClass ≫ imageConnecting ≫ imageRead) (1 : ℤ) = -3 := by
  simpa using coefficient_read 1

theorem coefficient_read_one_ne_three :
    (imageUpperClass ≫ imageConnecting ≫ imageRead) (1 : ℤ) ≠ 3 := by
  rw [coefficient_read_one]
  norm_num

theorem imageConnecting_ne_zero : imageConnecting ≠ 0 := by
  intro h
  have hx := coefficient_read_one
  simp only [h, Category.comp_zero, Category.zero_comp] at hx
  change (0 : ℤ) = -3 at hx
  norm_num at hx

end CochainComplex.TwoColumnIntMatrixClient.ExactFunctorTransport
