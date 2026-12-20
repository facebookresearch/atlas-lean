/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MappedKernelCoefficientNaturality
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Coefficient endomorphisms on kernel-comparison errors

Natural endomorphisms of a zero-preserving coefficient functor act on
its comparison-cokernel functor. The maps preserve identity, reversed
endomorphism multiplication, addition and zero. Thus every ring action
on the coefficient functor induces a ring action on its kernel errors.
The quotient-projection formula records the corresponding native kernel map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasKernels C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Coefficient-functor endomorphisms give a ring map to endomorphisms of its error functor. -/
def kernelComparisonCoefficientRingHom : End F →+* End F.kernelComparisonCokernelFunctor where
  toFun η := End.of (F.kernelComparisonCokernelCoefficientNatTrans F η.asHom)
  map_one' := by
    apply End.ext
    exact F.kernelComparisonCokernelCoefficientNatTrans_id
  map_mul' η θ := by
    apply End.ext
    exact F.kernelComparisonCokernelCoefficientNatTrans_comp F θ.asHom F η.asHom
  map_zero' := by
    apply End.ext
    exact F.kernelComparisonCokernelCoefficientNatTrans_zero
  map_add' η θ := by
    apply End.ext
    exact F.kernelComparisonCokernelCoefficientNatTrans_add η.asHom θ.asHom

/-- The ring map uses the existing natural change of comparison-cokernel functor. -/
@[simp]
theorem kernelComparisonCoefficientRingHom_asHom (η : End F) :
    (F.kernelComparisonCoefficientRingHom η).asHom =
      F.kernelComparisonCokernelCoefficientNatTrans F η.asHom := rfl

/-- The induced action on each error object retains the native quotient projection. -/
@[reassoc]
theorem kernelComparisonCoefficientRingHom_π (η : End F) (a : Arrow C) :
    cokernel.π (kernelComparison a.hom F) ≫
        (F.kernelComparisonCoefficientRingHom η).asHom.app a =
      kernel.map (F.map a.hom) (F.map a.hom) (η.asHom.app a.left) (η.asHom.app a.right)
          (η.asHom.naturality a.hom) ≫
        cokernel.π (kernelComparison a.hom F) :=
  F.kernelComparisonCokernelCoefficientNatTrans_app_π F η.asHom a

/-- The component action is the native cokernel map of the endomorphism comparison square. -/
theorem kernelComparisonCoefficientRingHom_app (η : End F) (a : Arrow C) :
    (F.kernelComparisonCoefficientRingHom η).asHom.app a =
      cokernel.map (kernelComparison a.hom F) (kernelComparison a.hom F)
        (η.asHom.app (kernel a.hom))
        (kernel.map (F.map a.hom) (F.map a.hom)
          (η.asHom.app a.left) (η.asHom.app a.right) (η.asHom.naturality a.hom))
        (kernelComparison_target_naturality a.hom F F η.asHom).symm :=
  F.kernelComparisonCokernelCoefficientNatTrans_app F η.asHom a

end CategoryTheory.Functor
