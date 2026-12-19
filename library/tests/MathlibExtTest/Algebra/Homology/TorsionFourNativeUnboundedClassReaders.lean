/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.TorsionFourNativeCoefficientUnitControls
public import MathlibExtTest.Algebra.Homology.UnboundedOriginalMiddleContractedHomologyRows

/-!
# Actual order-four tensor classes in the original unbounded complex

The native mapped original full/retained homotopy equivalence identifies image
homology with the coefficient-image retained module. Native zero-differential
data give the actual unit and readout in every integer degree.

The original first-coordinate module embedding inserts actual coefficient-unit
vectors. Native sections show their nonzero values survive in image homology,
even though the coefficient module is nonflat and the transformations are
noninvertible. No expected homology model is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.TorsionFourNativeCoefficientOperators

open CategoryTheory CategoryTheory.Category HomologicalComplex
open MathlibExtTest.UnboundedSplitContractingIntegerBlock

private theorem retained_image_f_zero (i : ℤ) :
    (((G.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i).f = 0 := by
  simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d]

private theorem retained_image_g_zero (i : ℤ) :
    (((G.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i).g = 0 := by
  simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d]

/-- Native zero-differential data read actual retained-image homology into
the coefficient image of the original two-coordinate module. The readout is
the native homology-data Iso map, without a preserved-homology premise. -/
def retainedClassReadout (i : ℤ) :
    ((G.mapHomologicalComplex (.up ℤ)).obj retainedComplex).homology i ⟶ G.obj retainedModule :=
  (ShortComplex.HomologyData.ofZeros
    (((G.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i)
    (by exact retained_image_f_zero i) (by exact retained_image_g_zero i)).left.homologyIso.hom

/-- The actual retained coefficient module supplies classes by the native
zero-differential homology-data inverse. This is an original module-image unit,
not a chosen or expected coefficient homology identification. -/
def retainedClassUnit (i : ℤ) : G.obj retainedModule ⟶
    ((G.mapHomologicalComplex (.up ℤ)).obj retainedComplex).homology i :=
  (ShortComplex.HomologyData.ofZeros
    (((G.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i)
    (by exact retained_image_f_zero i) (by exact retained_image_g_zero i)).left.homologyIso.inv

/-- The original retained class unit/readout composite is the native module
identity in every integer degree. It retains the actual original coefficient
module rather than imposing a faithful class reader as an assumption. -/
@[reassoc]
theorem retainedClassUnit_readout (i : ℤ) :
    retainedClassUnit i ≫ retainedClassReadout i = 𝟙 (G.obj retainedModule) :=
  (ShortComplex.HomologyData.ofZeros
    (((G.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i)
    (retained_image_f_zero i) (retained_image_g_zero i)).left.homologyIso.inv_hom_id

/-- Native image homology of the original full complex is read through the
actual mapped model projection and retained data. The coefficient is only
additive; no exactness or preserved original homology is supplied. -/
def fullClassReadout (i : ℤ) :
    ((G.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i ⟶ G.obj retainedModule :=
  ((G.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).hom ≫ retainedClassReadout i

/-- The original full-complex coefficient classes are given by the retained
unit and native inverse model homology map. Their producer is the actual
original inclusion and homotopy equivalence, without an expected Iso premise. -/
def fullClassUnit (i : ℤ) : G.obj retainedModule ⟶
    ((G.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i :=
  retainedClassUnit i ≫ ((G.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).inv

/-- The actual full-image class unit/readout identity holds at every
unbounded integer degree. Native inverse/hom cancellation gives the exact
original coefficient-module characteristic, including its torsion coordinates. -/
@[reassoc]
theorem fullClassUnit_readout (i : ℤ) :
    fullClassUnit i ≫ fullClassReadout i = 𝟙 (G.obj retainedModule) := by
  simp only [fullClassUnit, fullClassReadout, Category.assoc,
    Iso.inv_hom_id_assoc, retainedClassUnit_readout]

/-- The first original retained-coordinate embedding inserts an actual
coefficient-unit vector into the coefficient image of the retained module.
It is defined by the original integer embedding, before homology. -/
def firstCoefficientCoordinate (x : A) : G.obj retainedModule :=
  G.map firstEmbedding (coefficientUnit x)

/-- Nonzero coefficient vectors give nonzero original first-coordinate
coefficient images. The actual preserved embedding/projection section reads
the original coefficient unit, with no faithful coefficient hypothesis. -/
theorem firstCoefficientCoordinate_ne_zero (x : A) (hx : x ≠ 0) :
    firstCoefficientCoordinate x ≠ 0 := by
  intro h
  have hs : G.map firstEmbedding ≫ G.map firstProjection = 𝟙 (G.obj scalarModule) := by
    rw [← G.map_comp, coordinate_sections.1, G.map_id]
  have hh := ConcreteCategory.congr_hom hs (coefficientUnit x)
  change G.map firstProjection (firstCoefficientCoordinate x) = coefficientUnit x at hh
  rw [h, map_zero] at hh
  exact coefficientUnit_ne_zero x hx hh.symm

/-- An actual order-four coefficient vector supplies a native full-complex
class in the first original retained coordinate. Both its coefficient unit and
native original-model class unit are concrete, with no nonzero-class premise. -/
def firstFullCoefficientClass (i : ℤ) (x : A) :
    ((G.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i :=
  fullClassUnit i (firstCoefficientCoordinate x)

/-- Every nonzero original coefficient vector gives a nonzero native class
in each integer degree. The actual full class reader returns the original
nonzero coordinate image, even though the tensor coefficient is nonflat. -/
theorem firstFullCoefficientClass_ne_zero (i : ℤ) (x : A) (hx : x ≠ 0) :
    firstFullCoefficientClass i x ≠ 0 := by
  intro h
  have hh := ConcreteCategory.congr_hom (fullClassUnit_readout i) (firstCoefficientCoordinate x)
  change fullClassReadout i (firstFullCoefficientClass i x) = firstCoefficientCoordinate x at hh
  rw [h, map_zero] at hh
  exact firstCoefficientCoordinate_ne_zero x hx hh.symm

end MathlibExtTest.TorsionFourNativeCoefficientOperators
