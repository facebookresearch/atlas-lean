/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.NonflatUnboundedRetainedModelClasses

/-!
# Actual original operator maps on the unbounded model

The original retained integer operators give genuine cochain endomorphisms of
the zero-differential retained model. Composing with the actual full-model
projection and inclusion gives cochain maps on the unbounded full block. Their
coefficient-image homology is computed by the native zero-differential data and
the actual mapped HomotopyEquiv, retaining all original operators and order.

This connects the class actions to actual native homology maps; it does not
postulate a desired class action or exact tensor comparison. Nonflat coefficient
controls are inherited from the original actual tensor-model client.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category HomologicalComplex

/-- Every original retained integer operator is an actual cochain map of the
unbounded retained model. Its differential is the original zero differential,
so the chain equation does not assume invertibility or a commutation hypothesis. -/
def retainedOperatorMap (a : retainedModule ⟶ retainedModule) : retainedComplex ⟶ retainedComplex where
  f _ := a
  comm' i j hij := by
    have hj : j = i + 1 := hij.symm
    subst j
    simp only [retainedComplex, CochainComplex.of_d, Limits.zero_comp, Limits.comp_zero]

/-- The actual full-complex operator projects to the original retained model,
applies the retained cochain operator and includes it back. Its chain map is
constructed from the three original chain maps, without a homology-action premise. -/
def fullOperatorMap (a : retainedModule ⟶ retainedModule) : fullComplex ⟶ fullComplex :=
  projectionMap ≫ retainedOperatorMap a ≫ inclusionMap

/-- The zero original retained operator gives the zero full cochain operator.
Its actual map factors through the concrete retained projection and inclusion,
so the zero law holds before either coefficients or homology are applied. -/
@[simp]
theorem fullOperatorMap_zero : fullOperatorMap (0 : retainedModule ⟶ retainedModule) = 0 := by
  ext i
  change projection ≫ 0 ≫ inclusion = 0
  simp

/-- Composition of original retained operators is their actual cochain-map
composition in every integer degree. This verifies the original operator order
before either coefficients or homology are applied to the unbounded model. -/
theorem retainedOperatorMap_comp (a b : retainedModule ⟶ retainedModule) :
    retainedOperatorMap (a ≫ b) = retainedOperatorMap a ≫ retainedOperatorMap b := by
  ext i
  rfl

/-- Two actual full-model operators compose in the same original retained
order. The concrete retained inclusion/projection section cancels between
stages, with no inverse or homology-model condition supplied as a premise. -/
theorem fullOperatorMap_comp (a b : retainedModule ⟶ retainedModule) :
    fullOperatorMap (a ≫ b) = fullOperatorMap a ≫ fullOperatorMap b := by
  simp only [fullOperatorMap, retainedOperatorMap_comp, Category.assoc,
    inclusionMap_projectionMap_assoc, Category.id_comp]

/-- The original retained operator has its exact integer homology readout.
Native zero-differential homology-map data identify the actual middle operator,
rather than assuming the desired action on a chosen homology object. -/
theorem retainedOperatorMap_homology (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    homologyMap (retainedOperatorMap a) i = retainedReadout i ≫ a ≫ retainedUnit i := by
  let φ := (shortComplexFunctor V (.up ℤ) i).map (retainedOperatorMap a)
  have hh := (ShortComplex.HomologyMapData.ofZeros φ
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])).left.homologyMap_eq
  change homologyMap (retainedOperatorMap a) i = retainedReadout i ≫ a ≫ retainedUnit i at hh
  exact hh

/-- Original full-complex homology applies the concrete retained operator
between the actual model readout and class unit. This is the homology of the
original cochain map, using the native HomotopyEquiv and original integer data. -/
theorem fullOperatorMap_homology (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    homologyMap (fullOperatorMap a) i = fullReadout i ≫ a ≫ fullUnit i := by
  simp only [fullOperatorMap, homologyMap_comp, retainedOperatorMap_homology,
    fullReadout, fullUnit, Category.assoc]
  rfl

/-- The original full-complex class action has the actual native cochain map
as its producer. Its noncommuting integer operators are therefore controls of
native homology, not arbitrary endomorphisms of an asserted outcome object. -/
theorem originalClassAction_eq_nativeHomology (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    originalClassAction i a = homologyMap (fullOperatorMap a) i :=
  (fullOperatorMap_homology i a).symm

/-- The actual tensor-image retained operator is computed by the native zero-
differential data. Its original coefficient map is retained even though the
tensor coefficient does not preserve monomorphisms or original homology globally. -/
theorem tensor_retainedOperatorMap_homology (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (retainedOperatorMap a)) i =
      tensorRetainedReadout i ≫ F.map a ≫ tensorRetainedUnit i := by
  let φ := (shortComplexFunctor V (.up ℤ) i).map
    ((F.mapHomologicalComplex (.up ℤ)).map (retainedOperatorMap a))
  have hh := (ShortComplex.HomologyMapData.ofZeros φ
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])
    (by simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d])).left.homologyMap_eq
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (retainedOperatorMap a)) i =
    tensorRetainedReadout i ≫ F.map a ≫ tensorRetainedUnit i at hh
  exact hh

/-- Native homology of the actual coefficient-image full operator has the
original tensor retained map between its actual model readout and unit. The
coefficient need only be additive; the nonflat tensor model supplies all data. -/
theorem tensor_fullOperatorMap_homology (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i =
      tensorFullReadout i ≫ F.map a ≫ tensorFullUnit i := by
  simp only [fullOperatorMap, Functor.map_comp, homologyMap_comp,
    tensor_retainedOperatorMap_homology, tensorFullReadout, tensorFullUnit, Category.assoc]
  rfl

/-- The actual nonflat image operator has the precise coefficient class
characteristic. Acting on its native class unit and then reading the result
returns the original tensor coefficient operator, with no expected class law. -/
theorem tensor_fullOperatorMap_characteristic (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    tensorFullUnit i ≫
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i ≫
        tensorFullReadout i = F.map a := by
  simp only [tensor_fullOperatorMap_homology, Category.assoc,
    tensorFullUnit_readout_assoc, tensorFullUnit_readout, Category.id_comp, Category.comp_id]

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
