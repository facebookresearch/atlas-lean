/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.TorsionFourNativeUnboundedClassReaders

/-!
# Actual noncommuting coefficient actions on unbounded native homology

Native original-model Isos and zero-differential data retain arbitrary
coefficient transformations on the full class unit and readout. The two actual
order-four coefficient operators act on original coordinate classes by their
original module maps.

Their native homology maps are noncommuting in every integer degree. The
concrete first coefficient class is nonzero, so the controls do not assume a
desired action, faithful homology or an exact tensor coefficient.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.TorsionFourNativeCoefficientOperators

open CategoryTheory CategoryTheory.Category HomologicalComplex
open MathlibExtTest.UnboundedSplitContractingIntegerBlock

/-- An arbitrary actual coefficient transformation on the retained model
has its original middle-module map between the native retained class readout
and unit. Native zero-differential map data give this formula, without an
expected coefficient homology comparison. -/
theorem retained_coefficient_homology_map (τ : G ⟶ G) (i : ℤ) :
    homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app retainedComplex) i =
      retainedClassReadout i ≫ τ.app retainedModule ≫ retainedClassUnit i := by
  let φ := (shortComplexFunctor V (.up ℤ) i).map
    ((τ.mapHomologicalComplex (.up ℤ)).app retainedComplex)
  have hh := (ShortComplex.HomologyMapData.ofZeros φ
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])).left.homologyMap_eq
  change homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app retainedComplex) i =
    retainedClassReadout i ≫ τ.app retainedModule ≫ retainedClassUnit i at hh
  exact hh

/-- The actual full-complex native class unit commutes with an arbitrary
coefficient transformation. Native inverse-model naturality and retained
zero-differential data keep the original module component and original model
inclusion, with no exactness or invertibility premise. -/
@[reassoc]
theorem fullClassUnit_coefficient (τ : G ⟶ G) (i : ℤ) :
    fullClassUnit i ≫ homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i =
      τ.app retainedModule ≫ fullClassUnit i := by
  change retainedClassUnit i ≫
      ((G.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).inv ≫
        homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i =
    τ.app retainedModule ≫ retainedClassUnit i ≫
      ((G.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).inv
  rw [NativeHomotopyModels.coefficient_inv G G actualRetainedModel i τ,
    retained_coefficient_homology_map]
  simp only [Category.assoc, retainedClassUnit_readout_assoc, Category.id_comp]

/-- The actual class readout has the forward original-model coefficient
rectangle. The original middle module component is retained, while native
model and zero-differential data supply all comparison maps; no preserved
original homology is assumed. -/
@[reassoc]
theorem fullClassReadout_coefficient (τ : G ⟶ G) (i : ℤ) :
    homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i ≫ fullClassReadout i =
      fullClassReadout i ≫ τ.app retainedModule := by
  change homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i ≫
      ((G.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).hom ≫ retainedClassReadout i =
    ((G.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).hom ≫
      retainedClassReadout i ≫ τ.app retainedModule
  rw [← NativeHomotopyModels.coefficient_hom_assoc G G actualRetainedModel i τ,
    retained_coefficient_homology_map]
  simp only [Category.assoc, retainedClassUnit_readout, Category.comp_id]

/-- The original E12 transformation acts on the first retained coefficient
coordinate by its actual order-four module operator. Naturality on the original
integer embedding and native scalar-unit control prove the value, without a
preferred coefficient class or invertible component. -/
theorem upper_coefficient_coordinate (x : A) :
    upperTransformation.app retainedModule (firstCoefficientCoordinate x) =
      firstCoefficientCoordinate (coefficientUpper x) := by
  have hh := ConcreteCategory.congr_hom (upperTransformation.naturality firstEmbedding)
    (coefficientUnit x)
  simpa only [firstCoefficientCoordinate, upperTransformation_unit] using hh

/-- The E21 transformation retains the same original coefficient coordinate
under its actual lower operator. The native component is computed by original
embedding naturality, with no asserted coefficient-homology action. -/
theorem lower_coefficient_coordinate (x : A) :
    lowerTransformation.app retainedModule (firstCoefficientCoordinate x) =
      firstCoefficientCoordinate (coefficientLower x) := by
  have hh := ConcreteCategory.congr_hom (lowerTransformation.naturality firstEmbedding)
    (coefficientUnit x)
  simpa only [firstCoefficientCoordinate, lowerTransformation_unit] using hh

/-- Native homology of the original E12 coefficient transformation acts on
the actual full-complex class by the original upper coefficient map. The native
class-unit rectangle supplies this formula in every integer degree, without
an expected homology-action or exact tensor assumption. -/
theorem upper_full_coefficient_class (i : ℤ) (x : A) :
    homologyMap ((upperTransformation.mapHomologicalComplex (.up ℤ)).app fullComplex) i
      (firstFullCoefficientClass i x) = firstFullCoefficientClass i (coefficientUpper x) := by
  have hh := ConcreteCategory.congr_hom (fullClassUnit_coefficient upperTransformation i)
    (firstCoefficientCoordinate x)
  simpa only [firstFullCoefficientClass, upper_coefficient_coordinate] using hh

/-- The original E21 coefficient transformation acts on the same native
full-complex class by its actual lower coefficient map. The original order-four
coordinates and native original-model unit are retained in every unbounded degree. -/
theorem lower_full_coefficient_class (i : ℤ) (x : A) :
    homologyMap ((lowerTransformation.mapHomologicalComplex (.up ℤ)).app fullComplex) i
      (firstFullCoefficientClass i x) = firstFullCoefficientClass i (coefficientLower x) := by
  have hh := ConcreteCategory.congr_hom (fullClassUnit_coefficient lowerTransformation i)
    (firstCoefficientCoordinate x)
  simpa only [firstFullCoefficientClass, lower_coefficient_coordinate] using hh

/-- The two actual coefficient transformations have noncommuting native
homology maps in every integer degree. Their ordered values on the same
original first class are zero and that nonzero class, so neither faithful
homology nor a noncommuting outcome is assumed. -/
theorem native_coefficient_homology_not_commute (i : ℤ) :
    homologyMap ((upperTransformation.mapHomologicalComplex (.up ℤ)).app fullComplex) i ≫
        homologyMap ((lowerTransformation.mapHomologicalComplex (.up ℤ)).app fullComplex) i ≠
      homologyMap ((lowerTransformation.mapHomologicalComplex (.up ℤ)).app fullComplex) i ≫
        homologyMap ((upperTransformation.mapHomologicalComplex (.up ℤ)).app fullComplex) i := by
  intro h
  have hh := ConcreteCategory.congr_hom h (firstFullCoefficientClass i (1, 0))
  have hz : (0 : ((G.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i) =
      firstFullCoefficientClass i (1, 0) := by
    simpa [upper_full_coefficient_class, lower_full_coefficient_class,
      coefficientUpper, coefficientLower, firstFullCoefficientClass, firstCoefficientCoordinate,
      coefficientUnit] using hh
  exact firstFullCoefficientClass_ne_zero i (1, 0) coefficient_first_ne_zero hz.symm

end MathlibExtTest.TorsionFourNativeCoefficientOperators
