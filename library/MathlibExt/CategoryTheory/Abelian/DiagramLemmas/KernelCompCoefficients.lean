/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompNaturality
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Coefficient transport of the kernel-composition sequence

A functor preserving zero morphisms and the three specified kernels compares the
image of the native kernel-composition row with the row of the mapped morphisms.
The middle comparison uses the functor's composition identity. The comparisons
are natural for the original three-object squares, and their inclusion equations
retain the original kernel maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory

open Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

section Kernel

variable {X Y : C} (f : X ⟶ Y)
  [PreservesLimit (parallelPair f 0) F]

/-- The preserved-kernel comparison has the original mapped kernel inclusion. -/
@[reassoc]
lemma kernelCompCoefficientKernelIso_hom_ι :
    (PreservesKernel.iso F f).hom ≫ kernel.ι (F.map f) = F.map (kernel.ι f) := by
  rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]

variable {X' Y' : C} (f' : X' ⟶ Y')
  [PreservesLimit (parallelPair f' 0) F]

/-- Native kernel-map naturality gives the forward preserved-kernel square. -/
lemma kernelCompCoefficientKernelIso_naturality (a : X ⟶ X') (b : Y ⟶ Y')
    (hf : f ≫ b = a ≫ f') :
    F.map (kernel.map f f' a b hf) ≫ (PreservesKernel.iso F f').hom =
      (PreservesKernel.iso F f).hom ≫
        kernel.map (F.map f) (F.map f') (F.map a) (F.map b)
          (by rw [← F.map_comp, hf, F.map_comp]) := by
  apply (cancel_mono (kernel.ι (F.map f'))).mp
  simp only [Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι,
    kernel.map, kernel.lift_ι]
  rw [← F.map_comp, kernel.lift_ι]
  simp only [F.map_comp, ← Category.assoc, kernelComparison_comp_ι]

end Kernel

section Composite

variable {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
  [PreservesLimit (parallelPair f 0) F]
  [PreservesLimit (parallelPair g 0) F]
  [PreservesLimit (parallelPair (f ≫ g) 0) F]

/-- Kernel preservation and `map_comp` give the actual middle coefficient comparison. -/
def kernelCompCoefficientMiddleIso :
    F.obj (kernel (f ≫ g)) ≅ kernel (F.map f ≫ F.map g) :=
  PreservesKernel.iso F (f ≫ g) ≪≫
    kernel.mapIso (F.map (f ≫ g)) (F.map f ≫ F.map g) (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, F.map_comp])

/-- The middle comparison retains the mapped inclusion of the original composite kernel. -/
@[reassoc]
lemma kernelCompCoefficientMiddleIso_hom_ι :
    (kernelCompCoefficientMiddleIso F f g).hom ≫ kernel.ι (F.map f ≫ F.map g) =
      F.map (kernel.ι (f ≫ g)) := by
  change ((PreservesKernel.iso F (f ≫ g)).hom ≫
      kernel.map (F.map (f ≫ g)) (F.map f ≫ F.map g) (𝟙 _) (𝟙 _)
        (by simp only [Category.comp_id, Category.id_comp, F.map_comp])) ≫
      kernel.ι (F.map f ≫ F.map g) = _
  rw [Category.assoc]
  simp only [kernel.map, kernel.lift_ι, Category.comp_id]
  exact kernelCompCoefficientKernelIso_hom_ι F (f ≫ g)

/-- The three preserved kernels compare the mapped row with the native row of the images. -/
def kernelCompCoefficientIso :
    (kernelCompShortComplex f g).map F ≅ kernelCompShortComplex (F.map f) (F.map g) :=
  ShortComplex.isoMk (PreservesKernel.iso F f) (kernelCompCoefficientMiddleIso F f g)
    (PreservesKernel.iso F g)
    (by
      apply (cancel_mono (kernel.ι (F.map f ≫ F.map g))).mp
      change ((PreservesKernel.iso F f).hom ≫
          (kernelCompShortComplex (F.map f) (F.map g)).f) ≫
          kernel.ι (F.map f ≫ F.map g) =
        (F.map ((kernelCompShortComplex f g).f) ≫
          (kernelCompCoefficientMiddleIso F f g).hom) ≫
          kernel.ι (F.map f ≫ F.map g)
      calc
        _ = (PreservesKernel.iso F f).hom ≫ kernel.ι (F.map f) := by
          rw [Category.assoc, kernelCompShortComplex_f_ι]
        _ = F.map (kernel.ι f) := kernelCompCoefficientKernelIso_hom_ι F f
        _ = F.map ((kernelCompShortComplex f g).f ≫ kernel.ι (f ≫ g)) := by
          rw [kernelCompShortComplex_f_ι]
        _ = F.map ((kernelCompShortComplex f g).f) ≫ F.map (kernel.ι (f ≫ g)) :=
          F.map_comp _ _
        _ = _ := by rw [Category.assoc, kernelCompCoefficientMiddleIso_hom_ι])
    (by
      apply (cancel_mono (kernel.ι (F.map g))).mp
      change ((kernelCompCoefficientMiddleIso F f g).hom ≫
          (kernelCompShortComplex (F.map f) (F.map g)).g) ≫ kernel.ι (F.map g) =
        (F.map ((kernelCompShortComplex f g).g) ≫ (PreservesKernel.iso F g).hom) ≫
          kernel.ι (F.map g)
      calc
        _ = (kernelCompCoefficientMiddleIso F f g).hom ≫
            (kernel.ι (F.map f ≫ F.map g) ≫ F.map f) := by
          rw [Category.assoc, kernelCompShortComplex_g_ι]
        _ = ((kernelCompCoefficientMiddleIso F f g).hom ≫
            kernel.ι (F.map f ≫ F.map g)) ≫ F.map f :=
          (Category.assoc _ _ _).symm
        _ = F.map (kernel.ι (f ≫ g)) ≫ F.map f := by
          rw [kernelCompCoefficientMiddleIso_hom_ι]
        _ = F.map (kernel.ι (f ≫ g) ≫ f) := (F.map_comp _ _).symm
        _ = F.map ((kernelCompShortComplex f g).g ≫ kernel.ι g) := by
          rw [kernelCompShortComplex_g_ι]
        _ = F.map ((kernelCompShortComplex f g).g) ≫ F.map (kernel.ι g) :=
          F.map_comp _ _
        _ = _ := by rw [Category.assoc, kernelCompCoefficientKernelIso_hom_ι])

/-- First component of the coefficient comparison is the native preserved-kernel comparison. -/
@[simp]
lemma kernelCompCoefficientIso_hom_τ₁ :
    (kernelCompCoefficientIso F f g).hom.τ₁ = (PreservesKernel.iso F f).hom := rfl

/-- Middle component of the coefficient comparison includes the original `map_comp` transport. -/
@[simp]
lemma kernelCompCoefficientIso_hom_τ₂ :
    (kernelCompCoefficientIso F f g).hom.τ₂ = (kernelCompCoefficientMiddleIso F f g).hom := rfl

/-- Third component of the coefficient comparison is the native preserved-kernel comparison. -/
@[simp]
lemma kernelCompCoefficientIso_hom_τ₃ :
    (kernelCompCoefficientIso F f g).hom.τ₃ = (PreservesKernel.iso F g).hom := rfl

/-- An epimorphic image of the first map gives short exactness of the mapped row. -/
theorem kernelCompCoefficientIso_shortExact [Epi (F.map f)] :
    ((kernelCompShortComplex f g).map F).ShortExact :=
  ShortComplex.shortExact_of_iso (kernelCompCoefficientIso F f g).symm
    (kernelCompShortComplex_shortExact (F.map f) (F.map g))

section Naturality

variable {X' Y' Z' : C} (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
  [PreservesLimit (parallelPair f' 0) F]
  [PreservesLimit (parallelPair g' 0) F]
  [PreservesLimit (parallelPair (f' ≫ g') 0) F]

/-- Original triple squares commute with the coefficient comparison of kernel-composition rows. -/
theorem kernelCompCoefficientIso_naturality (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (F.mapShortComplex).map (kernelCompShortComplexMap a b c hf hg) ≫
        (kernelCompCoefficientIso F f' g').hom =
      (kernelCompCoefficientIso F f g).hom ≫
        kernelCompShortComplexMap (F.map a) (F.map b) (F.map c)
          (by rw [← F.map_comp, hf, F.map_comp])
          (by rw [← F.map_comp, hg, F.map_comp]) := by
  let hfF : F.map f ≫ F.map b = F.map a ≫ F.map f' := by
    rw [← F.map_comp, hf, F.map_comp]
  let hgF : F.map g ≫ F.map c = F.map b ≫ F.map g' := by
    rw [← F.map_comp, hg, F.map_comp]
  apply ShortComplex.Hom.ext
  · change F.map (kernel.map f f' a b hf) ≫ (PreservesKernel.iso F f').hom =
      (PreservesKernel.iso F f).hom ≫
        kernel.map (F.map f) (F.map f') (F.map a) (F.map b) hfF
    exact kernelCompCoefficientKernelIso_naturality F f f' a b hf
  · let w : (f ≫ g) ≫ c = a ≫ (f' ≫ g') :=
      kernelCompCompositeSquare a b c hf hg
    let wF : (F.map f ≫ F.map g) ≫ F.map c = F.map a ≫ (F.map f' ≫ F.map g') :=
      kernelCompCompositeSquare (F.map a) (F.map b) (F.map c) hfF hgF
    change F.map (kernel.map (f ≫ g) (f' ≫ g') a c w) ≫
        (kernelCompCoefficientMiddleIso F f' g').hom =
      (kernelCompCoefficientMiddleIso F f g).hom ≫
        kernel.map (F.map f ≫ F.map g) (F.map f' ≫ F.map g') (F.map a) (F.map c) wF
    apply (cancel_mono (kernel.ι (F.map f' ≫ F.map g'))).mp
    calc
      _ = F.map (kernel.map (f ≫ g) (f' ≫ g') a c w) ≫ F.map (kernel.ι (f' ≫ g')) := by
        rw [Category.assoc, kernelCompCoefficientMiddleIso_hom_ι]
      _ = F.map (kernel.map (f ≫ g) (f' ≫ g') a c w ≫ kernel.ι (f' ≫ g')) :=
        (F.map_comp _ _).symm
      _ = F.map (kernel.ι (f ≫ g) ≫ a) := by simp only [kernel.map, kernel.lift_ι]
      _ = F.map (kernel.ι (f ≫ g)) ≫ F.map a := F.map_comp _ _
      _ = _ := by
        rw [Category.assoc]
        simp only [kernel.map, kernel.lift_ι]
        rw [← Category.assoc, kernelCompCoefficientMiddleIso_hom_ι]
  · change F.map (kernel.map g g' b c hg) ≫ (PreservesKernel.iso F g').hom =
      (PreservesKernel.iso F g).hom ≫
        kernel.map (F.map g) (F.map g') (F.map b) (F.map c) hgF
    exact kernelCompCoefficientKernelIso_naturality F g g' b c hg

end Naturality

end Composite

end CategoryTheory
