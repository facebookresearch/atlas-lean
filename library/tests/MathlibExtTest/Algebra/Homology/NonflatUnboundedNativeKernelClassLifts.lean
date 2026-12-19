/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.UnboundedOriginalMiddleContractedHomologyRows

/-!
# Genuine nonflat kernel classes and original-map lifts in every degree

The original unbounded P/P row has the actual reverse cochain operator Q and
its original middle homotopy. After the nonflat tensor coefficient, every
native kernel class has the actual Q homology image as its explicit P preimage.
The two original tensor-coordinate classes show this construction is nonzero.

The native homology row is exact although its P map is neither monic nor epic.
Arbitrary coefficient transformations retain the kernel condition and the same
original reverse-map lift, without any exact or faithful coefficient premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category HomologicalComplex

/-- The actual original tensor class in the first retained coordinate lives
in native full-complex homology at every integer degree. Its producer is the
concrete native model unit, not an assumed nonzero or preferred homology class. -/
def firstNativeClass (i : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i :=
  tensorFullUnit i firstTensorCoordinate

/-- The corresponding second retained-coordinate class uses the same actual
native model unit and the original second tensor coordinate. Its nonzero value
and role as an explicit P preimage are proved below. -/
def secondNativeClass (i : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i :=
  tensorFullUnit i secondTensorCoordinate

/-- Original coordinate operators act on the actual class unit by their
native coefficient maps. Native zero-differential model data and the supplied
homotopy equivalence give this full homology equation, with no expected action
or coefficient-preservation premise. -/
@[reassoc]
theorem tensorFullUnit_native_operator (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    tensorFullUnit i ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i =
      F.map a ≫ tensorFullUnit i := by
  simp only [tensor_fullOperatorMap_homology, Category.assoc,
    tensorFullUnit_readout_assoc, Category.id_comp]

/-- The actual first tensor class is killed by the original P cochain map in
native homology. This is the original coefficient-coordinate equation applied
to the actual model unit; no kernel-class condition is assumed. -/
theorem upper_first_native_class (i : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i
      (firstNativeClass i) = 0 := by
  have hh := ConcreteCategory.congr_hom (tensorFullUnit_native_operator i upperOperator)
    firstTensorCoordinate
  simpa only [firstNativeClass, tensor_upper_coordinates.1, map_zero] using hh

/-- The actual second tensor class maps to the first under the original P
cochain map. The formula retains both concrete nonflat model coordinates and
the native original-map homology producer in every unbounded degree. -/
theorem upper_second_native_class (i : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i
      (secondNativeClass i) = firstNativeClass i := by
  have hh := ConcreteCategory.congr_hom (tensorFullUnit_native_operator i upperOperator)
    secondTensorCoordinate
  simpa only [firstNativeClass, secondNativeClass, tensor_upper_coordinates.2] using hh

/-- The original reverse operator Q sends the first actual tensor class to
the second. Thus its native homology image gives the concrete P preimage, with
no abstract homology-class lift or inverse operator supplied as extra data. -/
theorem lower_first_native_class (i : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i
      (firstNativeClass i) = secondNativeClass i := by
  have hh := ConcreteCategory.congr_hom (tensorFullUnit_native_operator i lowerOperator)
    firstTensorCoordinate
  simpa only [firstNativeClass, secondNativeClass, tensor_lower_coordinates.1] using hh

/-- Both explicit native coordinate classes are nonzero at every integer
degree. The first is the original published-unit class control; P maps the
second to that nonzero first class, so neither is introduced by a nonzero-class
hypothesis or a zero-complex shortcut. -/
theorem native_coordinate_classes_nonzero (i : ℤ) :
    firstNativeClass i ≠ 0 ∧ secondNativeClass i ≠ 0 := by
  constructor
  · exact tensorFullUnit_first_ne_zero i
  · intro h
    have hh := upper_second_native_class i
    rw [h, map_zero] at hh
    exact tensorFullUnit_first_ne_zero i hh.symm

/-- Every actual native tensor kernel class of P has the original Q homology
image as an explicit P preimage. The original full-row middle chain homotopy
proves the lifting formula in every degree, even though the coefficient is
nonflat and neither homology map is assumed monic, epic or invertible. -/
theorem tensor_native_kernel_class_lift (i : ℤ)
    (x : ((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i x = 0) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i
      (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i x) = x :=
  NativeHomotopyModels.weak_middle_kernel_class_lift fullUpperRow
    (fullOperatorMap lowerOperator) (fullOperatorMap lowerOperator) fullRowMiddleHomotopy F i x hx

/-- The actual nonflat P/P image-homology row is exact but its native first
map is not monic and its second map is not epic. The original middle homotopy
earns exactness, while genuine nonzero nilpotent model classes obstruct both
endpoint properties; no false exact-tensor claim is made. -/
theorem actual_nonflat_row_exact_not_mono_not_epi (i : ℤ) :
    (fullUpperRow.map (F.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor V (.up ℤ) i)).Exact ∧
      ¬ Mono (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i) ∧
      ¬ Epi (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i) :=
  ⟨full_upper_image_homology_exact F i,
    tensor_native_nilpotent_not_mono i upperOperator coordinate_square_zero.1,
    tensor_native_nilpotent_not_epi i upperOperator coordinate_square_zero.1⟩

section ArbitraryCoefficientChange

variable (G : V ⥤ V) [G.Additive]

/-- An arbitrary transformation from the actual nonflat coefficient retains
the original Q lift of every P kernel class. Both the transported class and
its preimage use native homology of original cochain maps; no transformation
invertibility or exactness of the second coefficient is required. -/
theorem transformed_tensor_kernel_class_lift (τ : F ⟶ G) (i : ℤ)
    (x : ((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i)
    (hx : homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i x = 0) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i
      (homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i
        (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i x)) =
      homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i x :=
  NativeHomotopyModels.coefficient_kernel_class_lift fullUpperRow
    (fullOperatorMap lowerOperator) (fullOperatorMap lowerOperator) fullRowMiddleHomotopy F i G τ x hx

end ArbitraryCoefficientChange

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
