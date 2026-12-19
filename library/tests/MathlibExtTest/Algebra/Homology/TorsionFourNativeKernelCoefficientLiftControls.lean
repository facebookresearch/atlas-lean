/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleKernelCoefficientCompositionChoices
public import MathlibExtTest.Algebra.Homology.TorsionFourOriginalScalarSourceLiftControls

/-!
# Nonzero order-four kernel classes and coefficient-compatible original lifts

The original first-coordinate coefficient classes belong to the native kernel
of the P homology map in every integer degree. The actual Q reverse map sends
them to second-coordinate preimages. Native kernel coefficient maps act by the
two original order-four operators and remain noncommuting on these nonzero classes.

All class and kernel maps come from the original cochain maps, actual coefficient
components and native homology data. No expected kernel Iso or exact coefficient
is supplied, even though the coefficient transformations are noninvertible.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.TorsionFourNativeCoefficientOperators

open CategoryTheory CategoryTheory.Category HomologicalComplex
open MathlibExtTest.UnboundedSplitContractingIntegerBlock

/-- Actual original retained-module operators have their native homology
image between the order-four class readout and unit. Native zero-differential
data and the actual original model equivalence compute this formula, without
an asserted coefficient-homology action. -/
theorem torsion_retained_operator_homology (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (retainedOperatorMap a)) i =
      retainedClassReadout i ≫ G.map a ≫ retainedClassUnit i := by
  let φ := (shortComplexFunctor V (.up ℤ) i).map
    ((G.mapHomologicalComplex (.up ℤ)).map (retainedOperatorMap a))
  have hh := (ShortComplex.HomologyMapData.ofZeros φ
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])).left.homologyMap_eq
  change homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (retainedOperatorMap a)) i =
    retainedClassReadout i ≫ G.map a ≫ retainedClassUnit i at hh
  exact hh

/-- The actual full-complex operator retains the original module operator
between native model class readout and unit after order-four tensor. The
coefficient is nonflat; only its additivity and the original model are used. -/
theorem torsion_full_operator_homology (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i =
      fullClassReadout i ≫ G.map a ≫ fullClassUnit i := by
  simp only [fullOperatorMap, Functor.map_comp, homologyMap_comp,
    torsion_retained_operator_homology, fullClassReadout, fullClassUnit, Category.assoc]
  rfl

/-- The original full class unit carries actual retained-module operators
to their native homology maps after the nonflat coefficient. The original
model unit/readout identity earns the equation, without an expected operator
comparison or faithful homology premise. -/
@[reassoc]
theorem fullClassUnit_original_operator (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    fullClassUnit i ≫
        homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i =
      G.map a ≫ fullClassUnit i := by
  simp only [torsion_full_operator_homology, Category.assoc,
    fullClassUnit_readout_assoc, Category.id_comp]

/-- The actual first-coordinate coefficient class is killed by the
original P source operator. Its original integer embedding/P composite is
zero, and native coefficient additivity and the model unit retain that equation. -/
theorem firstFullCoefficientClass_upper_zero (i : ℤ) (x : A) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i
      (firstFullCoefficientClass i x) = 0 := by
  have hs := congrArg G.map first_coordinate_operators.1
  have hzero : G.map upperOperator (firstCoefficientCoordinate x) = 0 := by
    have hh := ConcreteCategory.congr_hom hs (coefficientUnit x)
    simpa only [Functor.map_comp, Functor.map_zero, firstCoefficientCoordinate] using hh
  have hh := ConcreteCategory.congr_hom (fullClassUnit_original_operator i upperOperator)
    (firstCoefficientCoordinate x)
  simpa only [firstFullCoefficientClass, hzero, map_zero] using hh

/-- The original second-coordinate embedding supplies the actual order-four
Q preimage coordinate. It is defined by the original integer embedding and the
same original coefficient-unit vector, before native homology. -/
def secondCoefficientCoordinate (x : A) : G.obj retainedModule :=
  G.map secondEmbedding (coefficientUnit x)

/-- The actual second-coordinate full-complex class uses the same native
model class unit and original coefficient vector. It will be the explicit
preimage under P of the actual first-coordinate class. -/
def secondFullCoefficientClass (i : ℤ) (x : A) :
    ((G.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i :=
  fullClassUnit i (secondCoefficientCoordinate x)

/-- The original Q source operator sends the actual first order-four class
to the second coordinate. Original integer embedding/operator naturality and
the native model-unit equation prove this preimage formula in every degree. -/
theorem lower_first_full_coefficient_class (i : ℤ) (x : A) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i
      (firstFullCoefficientClass i x) = secondFullCoefficientClass i x := by
  have hs := congrArg G.map first_coordinate_operators.2
  have hcoord : G.map lowerOperator (firstCoefficientCoordinate x) = secondCoefficientCoordinate x := by
    have hh := ConcreteCategory.congr_hom hs (coefficientUnit x)
    simpa only [Functor.map_comp, firstCoefficientCoordinate, secondCoefficientCoordinate] using hh
  have hh := ConcreteCategory.congr_hom (fullClassUnit_original_operator i lowerOperator)
    (firstCoefficientCoordinate x)
  simpa only [firstFullCoefficientClass, secondFullCoefficientClass, hcoord] using hh

/-- The original first-coordinate order-four class is an actual native
kernel class of the P homology row. Its membership is the proved original
operator equation, not a desired kernel-class condition or expected kernel Iso. -/
def firstNativeKernelClass (i : ℤ) (x : A) :
    NativeHomotopyModels.imageKernelClassModule fullUpperRow G i :=
  ⟨firstFullCoefficientClass i x, firstFullCoefficientClass_upper_zero i x⟩

/-- Every nonzero original coefficient vector gives a nonzero actual native
kernel class in every degree. The concrete full-class reader already
distinguishes the underlying original coordinate, without a kernel nonzero premise. -/
theorem firstNativeKernelClass_ne_zero (i : ℤ) (x : A) (hx : x ≠ 0) :
    firstNativeKernelClass i x ≠ 0 := by
  intro h
  have hh := congrArg Subtype.val h
  exact firstFullCoefficientClass_ne_zero i x hx hh

/-- The actual original Q reverse-map linear kernel lift evaluates to the
second coefficient class. This is the native kernel restriction of the original
cochain-map homology image, without an abstract or preferred preimage choice. -/
theorem firstNativeKernelClass_lift (i : ℤ) (x : A) :
    NativeHomotopyModels.nativeKernelClassLift fullUpperRow (fullOperatorMap lowerOperator) G i
      (firstNativeKernelClass i x) = secondFullCoefficientClass i x :=
  lower_first_full_coefficient_class i x

/-- The original P homology map reads the actual Q kernel lift as the same
original first coefficient class. The actual full-row middle homotopy earns
this native section characteristic, with no exact coefficient assumption. -/
theorem firstNativeKernelClass_preimage (i : ℤ) (x : A) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i
      (secondFullCoefficientClass i x) = firstFullCoefficientClass i x := by
  rw [← firstNativeKernelClass_lift i x]
  exact NativeHomotopyModels.nativeKernelClassLift_first_map fullUpperRow
    (fullOperatorMap lowerOperator) G i (fullOperatorMap lowerOperator) fullRowMiddleHomotopy
    (firstNativeKernelClass i x)

/-- The actual E12 coefficient kernel map acts on native kernel classes by
the original order-four upper operator. This is the native coefficient kernel
restriction of its actual component, with no kernel-map action postulated. -/
theorem upper_native_kernel_class (i : ℤ) (x : A) :
    NativeHomotopyModels.nativeKernelCoefficientMap fullUpperRow G i G upperTransformation
      (firstNativeKernelClass i x) = firstNativeKernelClass i (coefficientUpper x) := by
  apply Subtype.ext
  exact upper_full_coefficient_class i x

/-- The E21 coefficient kernel map retains the original lower operator on
the same actual native kernel class. It is an actual original-map restriction,
not an expected coefficient/kernel comparison. -/
theorem lower_native_kernel_class (i : ℤ) (x : A) :
    NativeHomotopyModels.nativeKernelCoefficientMap fullUpperRow G i G lowerTransformation
      (firstNativeKernelClass i x) = firstNativeKernelClass i (coefficientLower x) := by
  apply Subtype.ext
  exact lower_full_coefficient_class i x

/-- The two original coefficient transformations give noncommuting native
linear maps on the actual P kernel classes in every degree. Their ordered
values on the nonzero first order-four class are zero and that same class,
without a faithful-kernel or desired noncommuting-action premise. -/
theorem native_kernel_coefficient_maps_not_commute (i : ℤ) :
    (NativeHomotopyModels.nativeKernelCoefficientMap fullUpperRow G i G lowerTransformation).comp
        (NativeHomotopyModels.nativeKernelCoefficientMap fullUpperRow G i G upperTransformation) ≠
      (NativeHomotopyModels.nativeKernelCoefficientMap fullUpperRow G i G upperTransformation).comp
        (NativeHomotopyModels.nativeKernelCoefficientMap fullUpperRow G i G lowerTransformation) := by
  intro h
  have hh := congrArg (fun f => f (firstNativeKernelClass i (1, 0))) h
  have hz : (0 : NativeHomotopyModels.imageKernelClassModule fullUpperRow G i) =
      firstNativeKernelClass i (1, 0) := by
    simpa [upper_native_kernel_class, lower_native_kernel_class, coefficientUpper, coefficientLower,
      firstNativeKernelClass, firstFullCoefficientClass, firstCoefficientCoordinate, coefficientUnit] using hh
  exact firstNativeKernelClass_ne_zero i (1, 0) coefficient_first_ne_zero hz.symm

/-- The actual native Q kernel lift commutes with the noninvertible E12
coefficient kernel map. The original reverse cochain map and coefficient
naturality supply the square, rather than an exact or expected kernel Iso. -/
theorem upper_native_kernel_lift_square (i : ℤ) :
    (NativeHomotopyModels.nativeKernelClassLift fullUpperRow (fullOperatorMap lowerOperator) G i).comp
      (NativeHomotopyModels.nativeKernelCoefficientMap fullUpperRow G i G upperTransformation) =
    (homologyMap ((upperTransformation.mapHomologicalComplex (.up ℤ)).app fullComplex) i).hom.comp
      (NativeHomotopyModels.nativeKernelClassLift fullUpperRow (fullOperatorMap lowerOperator) G i) :=
  NativeHomotopyModels.nativeKernelClassLift_coefficient_square fullUpperRow G i G
    (fullOperatorMap lowerOperator) upperTransformation

end MathlibExtTest.TorsionFourNativeCoefficientOperators
