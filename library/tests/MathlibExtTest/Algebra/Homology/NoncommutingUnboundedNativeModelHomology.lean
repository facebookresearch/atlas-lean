/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.UnboundedModelNativeOperatorClasses

/-!
# Ordered noncommuting native homology maps of the unbounded model

The two original nilpotent coordinate operators act by actual cochain maps on
the unbounded full complex. Their nonflat tensor images retain two nonzero
coordinate classes. The two ordered native homology composites are different:
one kills the first class, while the other retains it.

All coefficient-image homology actions are the native maps of the original
cochain operators, computed through the actual mapped HomotopyEquiv. The
noncommutativity and nilpotence are concrete controls; no ordered-model square,
nonzero class, Flat coefficient or expected homology comparison is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category HomologicalComplex

/-- The original first coordinate is killed by the upper nilpotent operator,
while the lower operator sends it to the second coordinate. These are actual
integer-linear map identities, before any coefficient or homology is applied. -/
theorem first_coordinate_operators :
    firstEmbedding ≫ upperOperator = 0 ∧ firstEmbedding ≫ lowerOperator = secondEmbedding := by
  constructor <;> ext x <;> rfl

/-- The original second coordinate is sent to the first by the upper operator
and killed by the lower. The identities preserve the original two-coordinate
integer order rather than assuming commuting or scalar operator behavior. -/
theorem second_coordinate_operators :
    secondEmbedding ≫ upperOperator = firstEmbedding ∧ secondEmbedding ≫ lowerOperator = 0 := by
  constructor <;> ext x <;> rfl

/-- The second tensor coordinate is genuinely nonzero: its original second
projection reads the same published nonzero tensor unit. The proof uses the
actual preserved section, even though the tensor coefficient is nonflat. -/
theorem secondTensorCoordinate_ne_zero : secondTensorCoordinate ≠ 0 := by
  intro h
  have hs : F.map secondEmbedding ≫ F.map secondProjection = 𝟙 (F.obj scalarModule) := by
    rw [← F.map_comp, coordinate_sections.2, F.map_id]
  have hv := ConcreteCategory.congr_hom hs MathlibExtTest.NativeIntegerCone.tensorTwo_unit
  change F.map secondProjection secondTensorCoordinate = MathlibExtTest.NativeIntegerCone.tensorTwo_unit at hv
  rw [h, map_zero] at hv
  exact MathlibExtTest.NativeIntegerCone.tensorTwo_unit_ne_zero hv.symm

/-- The upper coefficient-image operator kills the actual first tensor
coordinate and sends the second to the first. These are native coefficient
images of the two original integer map identities, with the same tensor unit. -/
theorem tensor_upper_coordinates :
    F.map upperOperator firstTensorCoordinate = 0 ∧
      F.map upperOperator secondTensorCoordinate = firstTensorCoordinate := by
  constructor
  · have h := ConcreteCategory.congr_hom (congrArg F.map first_coordinate_operators.1)
      MathlibExtTest.NativeIntegerCone.tensorTwo_unit
    simpa only [Functor.map_comp, Functor.map_zero, firstTensorCoordinate] using h
  · have h := ConcreteCategory.congr_hom (congrArg F.map second_coordinate_operators.1)
      MathlibExtTest.NativeIntegerCone.tensorTwo_unit
    simpa only [Functor.map_comp, firstTensorCoordinate, secondTensorCoordinate] using h

/-- The lower coefficient-image operator sends the first nonzero tensor
coordinate to the second and kills the second. Its actual action is not
replaced by an assumed scalar, invertible or commuting coefficient operator. -/
theorem tensor_lower_coordinates :
    F.map lowerOperator firstTensorCoordinate = secondTensorCoordinate ∧
      F.map lowerOperator secondTensorCoordinate = 0 := by
  constructor
  · have h := ConcreteCategory.congr_hom (congrArg F.map first_coordinate_operators.2)
      MathlibExtTest.NativeIntegerCone.tensorTwo_unit
    simpa only [Functor.map_comp, firstTensorCoordinate, secondTensorCoordinate] using h
  · have h := ConcreteCategory.congr_hom (congrArg F.map second_coordinate_operators.2)
      MathlibExtTest.NativeIntegerCone.tensorTwo_unit
    simpa only [Functor.map_comp, Functor.map_zero, secondTensorCoordinate] using h

/-- The two actual coefficient-image operators do not commute. Their ordered
composites on the first nonzero tensor coordinate are zero and the original
first coordinate respectively, so the coefficient order remains detectable. -/
theorem tensor_operators_not_commute :
    F.map upperOperator ≫ F.map lowerOperator ≠ F.map lowerOperator ≫ F.map upperOperator := by
  intro h
  have hv := ConcreteCategory.congr_hom h firstTensorCoordinate
  have hz : (0 : F.obj retainedModule) = firstTensorCoordinate := by
    simpa only [tensor_upper_coordinates.1, tensor_lower_coordinates.1,
      tensor_upper_coordinates.2, map_zero] using hv
  exact firstTensorCoordinate_ne_zero hz.symm

/-- Native image homology retains the original composition of two full
unbounded model operators. This is actual functoriality of the original
cochain maps, not composition of hand-chosen homology outcomes. -/
theorem tensor_full_operator_homology_comp (i : ℤ) (a b : retainedModule ⟶ retainedModule) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i ≫
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap b)) i =
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap (a ≫ b))) i := by
  rw [fullOperatorMap_comp, Functor.map_comp, homologyMap_comp]

/-- The actual two nilpotent full-complex operators give noncommuting native
tensor-image homology maps in every integer degree. Their original model class
characteristics recover the unequal coefficient operators, with no assumed
nonzero homology or faithful homology functor premise. -/
theorem tensor_native_homology_operators_not_commute (i : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i ≫
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i ≠
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i ≫
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i := by
  intro h
  apply tensor_operators_not_commute
  have hh := congrArg (fun f => tensorFullUnit i ≫ f ≫ tensorFullReadout i) h
  simpa only [tensor_full_operator_homology_comp, tensor_fullOperatorMap_characteristic,
    Functor.map_comp] using hh

/-- The actual upper full-model cochain map is square-zero. Its nilpotence
is the original integral coordinate law transported through the concrete
retained section, without a nilpotent homology map supplied as an assumption. -/
theorem upper_full_cochain_squared :
    fullOperatorMap upperOperator ≫ fullOperatorMap upperOperator = 0 := by
  rw [← fullOperatorMap_comp, coordinate_square_zero.1]
  exact fullOperatorMap_zero

/-- The actual upper native tensor-image homology map is square-zero in
every unbounded degree. Additive mapping and native homology preserve the
proved original cochain zero composite; no Flat coefficient shortcut is used. -/
theorem upper_native_tensor_homology_squared (i : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i ≫
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i = 0 := by
  rw [← homologyMap_comp, ← Functor.map_comp, upper_full_cochain_squared,
    Functor.map_zero, homologyMap_zero]

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
