/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectNaturalTransformation
public import MathlibExt.Algebra.Homology.HomologyCokernelComparisonFunctor

/-!
# Degreewise defect functors of the native homology comparison

The native short-complex functor at a degree transports row defect functors
to arbitrary homological complexes. Their objects are kernels and cokernels
of the existing degreewise comparison. Original coefficient transformations
act through the same row maps, with all category and index universes independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD uI

namespace HomologicalComplex.HomologyComparisonDefect

open CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} (c : ComplexShape ι) (i : ι)
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G]

/-- The native degree functor gives the kernel-defect functor on complexes. -/
def degreeKernelFunctor : HomologicalComplex C c ⥤ D :=
  HomologicalComplex.shortComplexFunctor C c i ⋙ kernelFunctor F

/-- It also gives the cokernel-defect functor on complexes. -/
def degreeCokernelFunctor : HomologicalComplex C c ⥤ D :=
  HomologicalComplex.shortComplexFunctor C c i ⋙ cokernelFunctor F

/-- The degreewise kernel object is the native kernel of the existing homology comparison. -/
lemma degreeKernelFunctor_obj (K : HomologicalComplex C c) :
    (degreeKernelFunctor c i F).obj K =
      kernel (HomologicalComplex.homologyCokernelComparison c K F i) := rfl

/-- The degreewise cokernel object is the native cokernel of that same comparison. -/
lemma degreeCokernelFunctor_obj (K : HomologicalComplex C c) :
    (degreeCokernelFunctor c i F).obj K =
      cokernel (HomologicalComplex.homologyCokernelComparison c K F i) := rfl

/-- A coefficient transformation acts naturally on every original degreewise kernel defect. -/
def degreeKernelCoefficient (τ : F ⟶ G) : degreeKernelFunctor c i F ⟶
    degreeKernelFunctor c i G :=
  whiskerLeft (HomologicalComplex.shortComplexFunctor C c i) (kernelCoefficientNatTrans F G τ)

/-- It acts naturally on every original degreewise cokernel defect. -/
def degreeCokernelCoefficient (τ : F ⟶ G) : degreeCokernelFunctor c i F ⟶
    degreeCokernelFunctor c i G :=
  whiskerLeft (HomologicalComplex.shortComplexFunctor C c i) (cokernelCoefficientNatTrans F G τ)

/-- The degreewise kernel action is the native coefficient map of the actual row at that degree. -/
@[simp]
lemma degreeKernelCoefficient_app (τ : F ⟶ G) (K : HomologicalComplex C c) :
    (degreeKernelCoefficient c i F G τ).app K = coefficientKernel F G (K.sc i) τ := rfl

/-- The degreewise cokernel action is the corresponding map of that same actual row. -/
@[simp]
lemma degreeCokernelCoefficient_app (τ : F ⟶ G) (K : HomologicalComplex C c) :
    (degreeCokernelCoefficient c i F G τ).app K = coefficientCokernel F G (K.sc i) τ := rfl

end HomologicalComplex.HomologyComparisonDefect
