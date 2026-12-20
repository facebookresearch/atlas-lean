/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MappedKernelShortComplex

/-!
# Naturality of mapped-kernel homology

A commuting square of original morphisms gives a map of mapped kernel
rows. Native kernel comparison naturality gives the map between their
comparison cokernels. The homology isomorphisms commute with these maps,
including their inverse directions, and the row maps retain identity and
composition. No preservation of kernels by the coefficient functor is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') [HasKernel f] [HasKernel g]

/-- A commuting original square maps the three terms of the mapped kernel rows. -/
def mappedKernelShortComplexMap (p : X ⟶ X') (q : Y ⟶ Y') (w : f ≫ q = p ≫ g) :
    F.mappedKernelShortComplex f ⟶ F.mappedKernelShortComplex g where
  τ₁ := F.map (kernel.map f g p q w)
  τ₂ := F.map p
  τ₃ := F.map q
  comm₁₂ := by rw [← F.map_comp, kernel.lift_ι, F.map_comp]
  comm₂₃ := by rw [← F.map_comp, ← F.map_comp, w]

/-- The identity original square gives the identity mapped-row map. -/
theorem mappedKernelShortComplexMap_id :
    F.mappedKernelShortComplexMap f f (𝟙 X) (𝟙 Y) (by simp) = 𝟙 _ := by
  have hk : kernel.map f f (𝟙 X) (𝟙 Y) (by simp) = 𝟙 _ := by
    apply (cancel_mono (kernel.ι f)).1
    simp only [kernel.lift_ι, Category.comp_id, Category.id_comp]
  apply ShortComplex.hom_ext
  · change F.map (kernel.map f f (𝟙 X) (𝟙 Y) (by simp)) = 𝟙 _
    rw [hk, F.map_id]
  · exact F.map_id X
  · exact F.map_id Y

/-- Composition of original squares gives composition of the mapped-row maps. -/
theorem mappedKernelShortComplexMap_comp
    {X'' Y'' : C} (h : X'' ⟶ Y'') [HasKernel h]
    (p : X ⟶ X') (q : Y ⟶ Y') (w : f ≫ q = p ≫ g)
    (p' : X' ⟶ X'') (q' : Y' ⟶ Y'') (w' : g ≫ q' = p' ≫ h) :
    F.mappedKernelShortComplexMap f h (p ≫ p') (q ≫ q')
        (by rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) =
      F.mappedKernelShortComplexMap f g p q w ≫
        F.mappedKernelShortComplexMap g h p' q' w' := by
  have hk : kernel.map f h (p ≫ p') (q ≫ q')
        (by rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) =
      kernel.map f g p q w ≫ kernel.map g h p' q' w' := by
    apply (cancel_mono (kernel.ι h)).1
    rw [kernel.lift_ι, Category.assoc, kernel.lift_ι, ← Category.assoc,
      kernel.lift_ι, Category.assoc]
  apply ShortComplex.hom_ext
  · change F.map (kernel.map f h (p ≫ p') (q ≫ q') _) = _
    rw [hk, F.map_comp]
  · exact F.map_comp p p'
  · exact F.map_comp q q'

/-- The native cycle-kernel identifications commute with the original square. -/
theorem mappedKernel_cyclesIso_naturality
    (p : X ⟶ X') (q : Y ⟶ Y') (w : f ≫ q = p ≫ g) :
    ShortComplex.cyclesMap (F.mappedKernelShortComplexMap f g p q w) ≫
        (F.mappedKernelShortComplex g).cyclesIsoKernel.hom =
      (F.mappedKernelShortComplex f).cyclesIsoKernel.hom ≫
        kernel.map (F.map f) (F.map g) (F.map p) (F.map q)
          (by rw [← F.map_comp, w, F.map_comp]) :=
  ShortComplex.cyclesIsoKernel_naturality (F.mappedKernelShortComplexMap f g p q w)


/-- The homology-cokernel identifications commute with the native comparison-cokernel map. -/
theorem mappedKernelHomologyIso_naturality
    (p : X ⟶ X') (q : Y ⟶ Y') (w : f ≫ q = p ≫ g) :
    ShortComplex.homologyMap (F.mappedKernelShortComplexMap f g p q w) ≫
        (F.mappedKernelHomologyIso g).hom =
      (F.mappedKernelHomologyIso f).hom ≫
        cokernel.map (kernelComparison f F) (kernelComparison g F)
          (F.map (kernel.map f g p q w))
          (kernel.map (F.map f) (F.map g) (F.map p) (F.map q)
            (by rw [← F.map_comp, w, F.map_comp]))
          (kernelComparison_comp_kernel_map f F g p q w) :=
  ShortComplex.homologyIsoCokernelLift_naturality (F.mappedKernelShortComplexMap f g p q w)


/-- The inverse comparison-cokernel identifications have the corresponding naturality formula. -/
theorem mappedKernelHomologyIso_inv_naturality
    (p : X ⟶ X') (q : Y ⟶ Y') (w : f ≫ q = p ≫ g) :
    (F.mappedKernelHomologyIso f).inv ≫
        ShortComplex.homologyMap (F.mappedKernelShortComplexMap f g p q w) =
      cokernel.map (kernelComparison f F) (kernelComparison g F)
          (F.map (kernel.map f g p q w))
          (kernel.map (F.map f) (F.map g) (F.map p) (F.map q)
            (by rw [← F.map_comp, w, F.map_comp]))
          (kernelComparison_comp_kernel_map f F g p q w) ≫
        (F.mappedKernelHomologyIso g).inv :=
  ShortComplex.homologyIsoCokernelLift_inv_naturality (F.mappedKernelShortComplexMap f g p q w)


end CategoryTheory.Functor
