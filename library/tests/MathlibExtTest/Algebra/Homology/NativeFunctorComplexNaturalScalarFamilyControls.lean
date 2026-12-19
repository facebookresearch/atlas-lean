/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexCoefficientTransformationReadout
public import MathlibExtTest.Algebra.Homology.ConnectedParallelFunctorComplexZModEight
public meta import Lean.Elab.Tactic.Omega

/-!
# Globally noninvertible natural coefficients and actual family homology

Scalar two and scalar three are native natural endomorphisms of the
identity module functor. On the original connected ZMod eight complex
family, scalar two is nonmonic on homology and scalar three is a
quasi-isomorphism. Scalar three is globally noninvertible because its
original integer component has no inverse. The original unbounded
family and its actual class controls come from the reviewed source.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace NativeFunctorComplexNaturalScalarFamilyControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex
open ConnectedParallelFunctorComplexZModEight

abbrev C := ModuleCat.{0} ℤ

/-- The original coefficient natural transformation is scalar two on every integer module. -/
def coefficientTwo : 𝟭 C ⟶ 𝟭 C := (2 : ℤ) • 𝟙 (𝟭 C)

/-- The original scalar-three natural transformation is not assumed invertible. -/
def coefficientThree : 𝟭 C ⟶ 𝟭 C := (3 : ℤ) • 𝟙 (𝟭 C)

/-- The original family retains the reviewed connected unbounded complex and both arrows. -/
abbrev originalFamily : WalkingParallelPair ⥤ CochainComplex C ℤ :=
  unboundedDiagramComplex.asFunctor

/-- The original integer component of scalar three has no inverse. -/
theorem coefficientThree_integer_not_isIso :
    ¬ IsIso (coefficientThree.app (ModuleCat.of ℤ ℤ)) := by
  intro h
  letI := h
  let Z := ModuleCat.of ℤ ℤ
  have hi := IsIso.inv_hom_id (coefficientThree.app Z)
  have hx := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) hi
  change (3 : ℤ) * (inv (coefficientThree.app Z)).hom (1 : ℤ) = 1 at hx
  omega

/-- Scalar three is a globally noninvertible actual coefficient transformation. -/
theorem coefficientThree_not_isIso : ¬ IsIso coefficientThree := by
  intro h
  letI := h
  exact coefficientThree_integer_not_isIso (inferInstance : IsIso (coefficientThree.app _))

/-- Every original scalar-three family map is invertible in all integer degrees. -/
theorem coefficientThree_original_component_isIso (j : WalkingParallelPair) :
    IsIso ((NatTrans.mapHomologicalComplex coefficientThree (ComplexShape.up ℤ)).app
      (originalFamily.obj j)) := by
  let f := (NatTrans.mapHomologicalComplex coefficientThree (ComplexShape.up ℤ)).app
    (originalFamily.obj j)
  letI : ∀ i : ℤ, IsIso (f.f i) := by
    intro i
    change IsIso threeMap
    exact threeIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components f

/-- Actual scalar-three maps are quasi-isomorphisms on every original family component. -/
theorem coefficientThree_original_component_quasiIso (j : WalkingParallelPair) :
    QuasiIso ((NatTrans.mapHomologicalComplex coefficientThree (ComplexShape.up ℤ)).app
      (originalFamily.obj j)) := by
  letI := coefficientThree_original_component_isIso j
  infer_instance

/-- Native assembly retains the actual scalar-three family quasi-isomorphism. -/
theorem coefficientThree_assembled_quasiIso :
    QuasiIso (ofFunctorMap
      (whiskerLeft originalFamily
        (NatTrans.mapHomologicalComplex coefficientThree (ComplexShape.up ℤ)))) := by
  apply (coefficientTransformation_quasiIso_iff coefficientThree originalFamily).mpr
  exact coefficientThree_original_component_quasiIso

/-- The original scalar-two family homology map is nonmonic at its actual first object. -/
theorem coefficientTwo_original_homology_not_mono (i : ℤ) :
    ¬ Mono (homologyMap
      ((NatTrans.mapHomologicalComplex coefficientTwo (ComplexShape.up ℤ)).app
        (originalFamily.obj .zero)) i) := by
  change ¬ Mono (ShortComplex.homologyMap leftRowMap)
  exact left_homologyMap_not_mono

/-- Actual assembled homology still detects the original scalar-two class loss in every degree. -/
theorem coefficientTwo_assembled_homology_not_mono (i : ℤ) :
    ¬ Mono (homologyMap (ofFunctorMap
      (whiskerLeft originalFamily
        (NatTrans.mapHomologicalComplex coefficientTwo (ComplexShape.up ℤ)))) i) := by
  intro h
  have hj := (coefficientTransformation_homologyMap_mono_iff
    coefficientTwo originalFamily i).mp h .zero
  exact coefficientTwo_original_homology_not_mono i hj

end NativeFunctorComplexNaturalScalarFamilyControls
