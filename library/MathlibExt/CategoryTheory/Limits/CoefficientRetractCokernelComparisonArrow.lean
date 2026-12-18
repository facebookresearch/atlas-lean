/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CoefficientRetractCokernelComparisons

/-!
# Actual retract of native cokernel comparison arrows

The original coefficient components and canonical cokernel maps form a retract
of the native comparison arrows coker(Ff)→F(coker f) and coker(Gf)→G(coker f).
Native retract-stable morphism properties then descend Iso/Mono/Epi of the larger
comparison to the smaller one. This distinguishes the actual original coefficient
retract and cokernel direction from an assumed comparison-model or kernel outcome.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} (r : Retract F G)
  {X Y : C} (f : X ⟶ Y) [HasCokernel f]
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [HasCokernel (F.map f)] [HasCokernel (G.map f)]

/-- **Native original cokernel comparisons form an actual comparison-arrow retract.**
For r:F◁G, the domain maps are the native original cokernel maps of
r.i,r.r and the target maps are actual r components at coker(f).
Original comparison naturality earns both arrow squares, while actual coefficient
and cokernel retract identities earn the composite identity. No expected Iso is supplied.

Source: derived here.
-/
def coefficientCokernelComparisonRetractArrow :
    RetractArrow (cokernelComparison f F) (cokernelComparison f G) where
  i := Arrow.homMk (coefficientCokernelRetract r f).i (r.i.app (cokernel f))
    (cokernelComparison_coefficientInclusion r f).symm
  r := Arrow.homMk (coefficientCokernelRetract r f).r (r.r.app (cokernel f))
    (cokernelComparison_coefficientRetraction r f).symm
  retract := by
    apply Arrow.hom_ext
    · exact (coefficientCokernelRetract r f).retract
    · exact Retract.retract_app r (cokernel f)

/-- **An actual larger cokernel comparison isomorphism descends through the coefficient retract.**
For original r and f, the actual comparison arrow retract and native stability
of isomorphisms imply IsIso κF from IsIso κG. The original cokernel objects
and coefficient directions are retained, without expected F-cokernel preservation
or a desired comparison isomorphism premise.

Source: derived here.
-/
theorem coefficientCokernelComparison_isIso [IsIso (cokernelComparison f G)] :
    IsIso (cokernelComparison f F) :=
  MorphismProperty.of_retract (P := MorphismProperty.isomorphisms D)
    (coefficientCokernelComparisonRetractArrow r f) (by infer_instance)

/-- **An actual larger cokernel comparison monomorphism descends through the coefficient retract.**
For r and f, native arrow retract stability gives Mono κF from Mono κG.
Only actual original maps and comparison characteristics are used; no target
kernel chart, full coefficient exactness or expected smaller comparison property is assumed.

Source: derived here.
-/
theorem coefficientCokernelComparison_mono [Mono (cokernelComparison f G)] :
    Mono (cokernelComparison f F) :=
  MorphismProperty.of_retract (P := MorphismProperty.monomorphisms D)
    (coefficientCokernelComparisonRetractArrow r f) (by infer_instance)

/-- **An actual larger cokernel comparison epimorphism descends through the coefficient retract.**
For r and f, native stability of epimorphisms under actual arrow retracts gives
Epi κF from Epi κG. The original coefficient/cokernel direction is unchanged,
and no desired quotient model or expected inverse/factorization outcome is supplied.

Source: derived here.
-/
theorem coefficientCokernelComparison_epi [Epi (cokernelComparison f G)] :
    Epi (cokernelComparison f F) :=
  MorphismProperty.of_retract (P := MorphismProperty.epimorphisms D)
    (coefficientCokernelComparisonRetractArrow r f) (by infer_instance)

end CategoryTheory.Limits.WeightedKernel
