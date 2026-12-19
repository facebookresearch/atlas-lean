/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexAssemblyAdditive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual original kernel and cokernel comparisons of assembly

The earned original functor-complex equivalence supplies the actual
equivalence dictionary for assembly. Native kernel and cokernel
preservation then give the original comparison maps and their native
naturality. No expected comparison isomorphism, global coefficient
preservation or homology-functor exactness is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  {F G F' G' : J ⥤ HomologicalComplex D c}

local notation "A" => functorToComplexOfFunctors (J := J) (D := D) (c := c)

local instance assembly_isEquivalence : A.IsEquivalence := by
  change (functorComplexEquivalence (J := J) (D := D) (c := c)).inverse.IsEquivalence
  infer_instance

/-- The earned original assembly equivalence preserves the actual source kernel diagram. -/
def ofFunctorKernelComparisonIso (a : F ⟶ G) :
    ofFunctor (kernel a) ≅ kernel (ofFunctorMap a) :=
  PreservesKernel.iso A a

/-- The original native assembly kernel chart retains its actual inclusion. -/
theorem ofFunctorKernelComparisonIso_hom_ι (a : F ⟶ G) :
    (ofFunctorKernelComparisonIso a).hom ≫ kernel.ι (ofFunctorMap a) =
      ofFunctorMap (kernel.ι a) := by
  rw [show (ofFunctorKernelComparisonIso a).hom = kernelComparison a A from
    PreservesKernel.iso_hom A a]
  exact kernelComparison_comp_ι a A

/-- The inverse original assembly kernel chart retains the mapped native source inclusion. -/
theorem ofFunctorKernelComparisonIso_inv_ι (a : F ⟶ G) :
    (ofFunctorKernelComparisonIso a).inv ≫ ofFunctorMap (kernel.ι a) =
      kernel.ι (ofFunctorMap a) :=
  PreservesKernel.iso_inv_ι A a

/-- The earned original assembly equivalence preserves the actual source cokernel diagram. -/
def ofFunctorCokernelComparisonIso (a : F ⟶ G) :
    ofFunctor (cokernel a) ≅ cokernel (ofFunctorMap a) :=
  PreservesCokernel.iso A a

/-- The original native assembly cokernel chart retains its actual projection. -/
theorem ofFunctorCokernelComparisonIso_π_hom (a : F ⟶ G) :
    ofFunctorMap (cokernel.π a) ≫ (ofFunctorCokernelComparisonIso a).hom =
      cokernel.π (ofFunctorMap a) :=
  PreservesCokernel.π_iso_hom A a

/-- The inverse original assembly cokernel chart retains the mapped native source projection. -/
theorem ofFunctorCokernelComparisonIso_π_inv (a : F ⟶ G) :
    cokernel.π (ofFunctorMap a) ≫ (ofFunctorCokernelComparisonIso a).inv =
      ofFunctorMap (cokernel.π a) := by
  rw [show (ofFunctorCokernelComparisonIso a).inv = cokernelComparison a A from
    PreservesCokernel.iso_inv A a]
  exact π_comp_cokernelComparison a A

/-- Original source squares retain native kernel comparison naturality under actual assembly. -/
theorem ofFunctorKernelComparisonIso_naturality
    (a : F ⟶ G) (b : F' ⟶ G') (p : F ⟶ F') (q : G ⟶ G') (w : a ≫ q = p ≫ b) :
    kernel.map (ofFunctorMap a) (ofFunctorMap b) (ofFunctorMap p) (ofFunctorMap q)
        (by simpa only [Functor.map_comp] using congrArg A.map w) ≫
          (ofFunctorKernelComparisonIso b).inv =
      (ofFunctorKernelComparisonIso a).inv ≫ ofFunctorMap (kernel.map a b p q w) := by
  simpa only [] using kernel_map_comp_preserves_kernel_iso_inv A a b p q w

/-- Original source squares retain native cokernel comparison naturality under actual assembly. -/
theorem ofFunctorCokernelComparisonIso_naturality
    (a : F ⟶ G) (b : F' ⟶ G') (p : F ⟶ F') (q : G ⟶ G') (w : a ≫ q = p ≫ b) :
    (ofFunctorCokernelComparisonIso a).hom ≫
        cokernel.map (ofFunctorMap a) (ofFunctorMap b) (ofFunctorMap p) (ofFunctorMap q)
          (by simpa only [Functor.map_comp] using congrArg A.map w) =
      ofFunctorMap (cokernel.map a b p q w) ≫ (ofFunctorCokernelComparisonIso b).hom := by
  simpa only [] using preserves_cokernel_iso_comp_cokernel_map A a b p q w

end HomologicalComplex
