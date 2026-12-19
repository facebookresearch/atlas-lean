/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyReadoutIso
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Actual kernel and cokernel charts of original assembled homology maps

The earned original homology readout supplies the actual commuting
square of isomorphisms. Native kernel.mapIso and cokernel.mapIso
therefore compare the original assembled maps and pointwise family
maps. Their characteristic equations retain the original inclusions
and projections. No preservation of kernels by a coefficient and no
expected kernel or cokernel isomorphism are assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  {F G : J ⥤ HomologicalComplex D c}
  (a : F ⟶ G) (i : ι)

local notation "f" => homologyMap (ofFunctorMap a) i
local notation "g" => whiskerRight a (homologyFunctor D c i)

/-- Native original readout maps earn the actual assembled homology kernel chart. -/
def ofFunctorHomologyKernelIso : kernel f ≅ kernel g :=
  kernel.mapIso f g (ofFunctorHomologyIso F i) (ofFunctorHomologyIso G i)
    (ofFunctorHomologyIso_hom_naturality a i)

/-- The actual kernel chart retains the original native inclusion and homology readout. -/
theorem ofFunctorHomologyKernelIso_hom_ι :
    (ofFunctorHomologyKernelIso a i).hom ≫ kernel.ι g =
      kernel.ι f ≫ (ofFunctorHomologyIso F i).hom := by
  exact kernel.lift_ι _ _ _

/-- The inverse actual kernel chart retains the original inclusion and inverse readout. -/
theorem ofFunctorHomologyKernelIso_inv_ι :
    (ofFunctorHomologyKernelIso a i).inv ≫ kernel.ι f =
      kernel.ι g ≫ (ofFunctorHomologyIso F i).inv := by
  exact kernel.lift_ι _ _ _

/-- Native original readout maps earn the actual assembled homology cokernel chart. -/
def ofFunctorHomologyCokernelIso : cokernel f ≅ cokernel g :=
  cokernel.mapIso f g (ofFunctorHomologyIso F i) (ofFunctorHomologyIso G i)
    (ofFunctorHomologyIso_hom_naturality a i)

/-- The actual cokernel chart retains the original native projection and homology readout. -/
theorem ofFunctorHomologyCokernelIso_π_hom :
    cokernel.π f ≫ (ofFunctorHomologyCokernelIso a i).hom =
      (ofFunctorHomologyIso G i).hom ≫ cokernel.π g := by
  exact cokernel.π_desc _ _ _

/-- The inverse actual cokernel chart retains the original projection and inverse readout. -/
theorem ofFunctorHomologyCokernelIso_π_inv :
    cokernel.π g ≫ (ofFunctorHomologyCokernelIso a i).inv =
      (ofFunctorHomologyIso G i).inv ≫ cokernel.π f := by
  exact cokernel.π_desc _ _ _

/-- The actual kernel chart identifies original zero classes of the native kernel inclusion. -/
theorem ofFunctorHomologyKernelIso_zero_iff
    {P : J ⥤ D} (q : P ⟶ kernel f) :
    q ≫ (ofFunctorHomologyKernelIso a i).hom = 0 ↔ q = 0 := by
  constructor
  · intro h
    apply (cancel_mono (ofFunctorHomologyKernelIso a i).hom).mp
    simpa only [Category.zero_comp] using h
  · intro h
    rw [h, Category.zero_comp]

/-- The actual cokernel chart identifies original zero observation maps. -/
theorem ofFunctorHomologyCokernelIso_zero_iff
    {P : J ⥤ D} (q : cokernel g ⟶ P) :
    (ofFunctorHomologyCokernelIso a i).hom ≫ q = 0 ↔ q = 0 := by
  constructor
  · intro h
    apply (cancel_epi (ofFunctorHomologyCokernelIso a i).hom).mp
    simpa only [Category.comp_zero] using h
  · intro h
    rw [h, Category.comp_zero]

/-- Original zero homology-kernel objects are reflected by the earned actual kernel chart. -/
theorem ofFunctorHomologyKernel_isZero_iff :
    IsZero (kernel f) ↔ IsZero (kernel g) := by
  constructor
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    have hf : (ofFunctorHomologyKernelIso a i).hom = 0 := h.eq_of_src _ _
    rw [← (ofFunctorHomologyKernelIso a i).inv_hom_id, hf, Category.comp_zero]
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    have hi : (ofFunctorHomologyKernelIso a i).inv = 0 := h.eq_of_src _ _
    rw [← (ofFunctorHomologyKernelIso a i).hom_inv_id, hi, Category.comp_zero]

/-- Original zero homology-cokernel objects are reflected by the earned actual cokernel chart. -/
theorem ofFunctorHomologyCokernel_isZero_iff :
    IsZero (cokernel f) ↔ IsZero (cokernel g) := by
  constructor
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    have hf : (ofFunctorHomologyCokernelIso a i).hom = 0 := h.eq_of_src _ _
    rw [← (ofFunctorHomologyCokernelIso a i).inv_hom_id, hf, Category.comp_zero]
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    have hi : (ofFunctorHomologyCokernelIso a i).inv = 0 := h.eq_of_src _ _
    rw [← (ofFunctorHomologyCokernelIso a i).hom_inv_id, hi, Category.comp_zero]

end HomologicalComplex
