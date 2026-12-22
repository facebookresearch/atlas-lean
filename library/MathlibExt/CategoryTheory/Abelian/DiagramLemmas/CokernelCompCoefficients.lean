/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelCompExactness
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Selective coefficient transport of the cokernel-composition row

Preservation of the three specified cokernels compares the image of the original
row with the native row of the mapped arrows. The original quotient projections
and original commuting squares determine this comparison. Short exactness is
controlled by the actual mapped kernel-to-cokernel obstruction; monicity of the
mapped second arrow supplies a useful sufficient condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory

open Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

section Cokernel

variable {X Y : C} (f : X ⟶ Y)
  [PreservesColimit (parallelPair f 0) F]

/-- The inverse native cokernel comparison has the original mapped quotient projection. -/
@[reassoc]
lemma cokernelCompCoefficientIso_π_inv :
    cokernel.π (F.map f) ≫ (PreservesCokernel.iso F f).inv = F.map (cokernel.π f) := by
  rw [PreservesCokernel.iso_inv, π_comp_cokernelComparison]

/-- The forward native comparison retains the original mapped quotient projection. -/
@[reassoc]
lemma cokernelCompCoefficientIso_map_π_hom :
    F.map (cokernel.π f) ≫ (PreservesCokernel.iso F f).hom = cokernel.π (F.map f) := by
  rw [← cokernelCompCoefficientIso_π_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Preservation of this specific cokernel makes its original mapped quotient projection epi. -/
lemma cokernelCompCoefficientMap_π_epi : Epi (F.map (cokernel.π f)) := by
  rw [← cokernelCompCoefficientIso_π_inv]
  infer_instance

variable {X' Y' : C} (f' : X' ⟶ Y')
  [PreservesColimit (parallelPair f' 0) F]

/-- Original cokernel squares commute with the forward native coefficient comparisons. -/
lemma cokernelCompCoefficientIso_naturality_column (a : X ⟶ X') (b : Y ⟶ Y')
    (hf : f ≫ b = a ≫ f') :
    F.map (cokernel.map f f' a b hf) ≫ (PreservesCokernel.iso F f').hom =
      (PreservesCokernel.iso F f).hom ≫
        cokernel.map (F.map f) (F.map f') (F.map a) (F.map b)
          (by rw [← F.map_comp, hf, F.map_comp]) := by
  haveI := cokernelCompCoefficientMap_π_epi F f
  apply (cancel_epi (F.map (cokernel.π f))).mp
  calc
    _ = F.map (cokernel.π f ≫ cokernel.map f f' a b hf) ≫
        (PreservesCokernel.iso F f').hom := by rw [F.map_comp, Category.assoc]
    _ = F.map (b ≫ cokernel.π f') ≫ (PreservesCokernel.iso F f').hom := by
      simp [cokernel.map]
    _ = F.map b ≫ (F.map (cokernel.π f') ≫ (PreservesCokernel.iso F f').hom) := by
      rw [F.map_comp, Category.assoc]
    _ = F.map b ≫ cokernel.π (F.map f') := by rw [cokernelCompCoefficientIso_map_π_hom]
    _ = _ := by
      rw [← Category.assoc, cokernelCompCoefficientIso_map_π_hom]
      simp [cokernel.map]

end Cokernel

section Composite

variable {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
  [PreservesColimit (parallelPair f 0) F]
  [PreservesColimit (parallelPair g 0) F]
  [PreservesColimit (parallelPair (f ≫ g) 0) F]

/-- The native composite-cokernel comparison includes the original functor composition identity. -/
def cokernelCompCoefficientMiddleIso :
    F.obj (cokernel (f ≫ g)) ≅ cokernel (F.map f ≫ F.map g) :=
  PreservesCokernel.iso F (f ≫ g) ≪≫
    cokernel.mapIso (F.map (f ≫ g)) (F.map f ≫ F.map g) (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, F.map_comp])

/-- The inverse middle comparison retains the original mapped composite quotient projection. -/
@[reassoc]
lemma cokernelCompCoefficientMiddleIso_π_inv :
    cokernel.π (F.map f ≫ F.map g) ≫ (cokernelCompCoefficientMiddleIso F f g).inv =
      F.map (cokernel.π (f ≫ g)) := by
  change cokernel.π (F.map f ≫ F.map g) ≫
      (cokernel.map (F.map f ≫ F.map g) (F.map (f ≫ g)) (𝟙 _) (𝟙 _)
        (by simp only [Category.comp_id, Category.id_comp, F.map_comp]) ≫
        (PreservesCokernel.iso F (f ≫ g)).inv) = _
  rw [← Category.assoc]
  simpa only [cokernel.map, cokernel.π_desc, Category.id_comp] using
    cokernelCompCoefficientIso_π_inv F (f ≫ g)

/-- The forward middle comparison retains the original mapped composite quotient projection. -/
@[reassoc]
lemma cokernelCompCoefficientMiddleIso_map_π_hom :
    F.map (cokernel.π (f ≫ g)) ≫ (cokernelCompCoefficientMiddleIso F f g).hom =
      cokernel.π (F.map f ≫ F.map g) := by
  rw [← cokernelCompCoefficientMiddleIso_π_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The three specified cokernels compare the original mapped row with the actual image row. -/
def cokernelCompCoefficientIso :
    (cokernelCompShortComplex f g).map F ≅
      cokernelCompShortComplex (F.map f) (F.map g) :=
  ShortComplex.isoMk (PreservesCokernel.iso F f) (cokernelCompCoefficientMiddleIso F f g)
    (PreservesCokernel.iso F g)
    (by
      haveI := cokernelCompCoefficientMap_π_epi F f
      apply (cancel_epi (F.map (cokernel.π f))).mp
      calc
        _ = (F.map (cokernel.π f) ≫ (PreservesCokernel.iso F f).hom) ≫
            (cokernelCompShortComplex (F.map f) (F.map g)).f :=
          (Category.assoc _ _ _).symm
        _ = F.map g ≫ cokernel.π (F.map f ≫ F.map g) := by
          rw [cokernelCompCoefficientIso_map_π_hom, cokernelCompShortComplex_f_π]
        _ = F.map g ≫ (F.map (cokernel.π (f ≫ g)) ≫
            (cokernelCompCoefficientMiddleIso F f g).hom) := by
          rw [cokernelCompCoefficientMiddleIso_map_π_hom]
        _ = F.map (g ≫ cokernel.π (f ≫ g)) ≫
            (cokernelCompCoefficientMiddleIso F f g).hom := by
          rw [F.map_comp, Category.assoc]
        _ = F.map (cokernel.π f ≫ (cokernelCompShortComplex f g).f) ≫
            (cokernelCompCoefficientMiddleIso F f g).hom := by
          rw [cokernelCompShortComplex_f_π]
        _ = _ := by simp only [ShortComplex.map, F.map_comp, Category.assoc])
    (by
      haveI := cokernelCompCoefficientMap_π_epi F (f ≫ g)
      apply (cancel_epi (F.map (cokernel.π (f ≫ g)))).mp
      calc
        _ = (F.map (cokernel.π (f ≫ g)) ≫ (cokernelCompCoefficientMiddleIso F f g).hom) ≫
            (cokernelCompShortComplex (F.map f) (F.map g)).g :=
          (Category.assoc _ _ _).symm
        _ = cokernel.π (F.map g) := by
          rw [cokernelCompCoefficientMiddleIso_map_π_hom, cokernelCompShortComplex_g_π]
        _ = F.map (cokernel.π g) ≫ (PreservesCokernel.iso F g).hom :=
          (cokernelCompCoefficientIso_map_π_hom F g).symm
        _ = F.map (cokernel.π (f ≫ g) ≫ (cokernelCompShortComplex f g).g) ≫
            (PreservesCokernel.iso F g).hom := by rw [cokernelCompShortComplex_g_π]
        _ = _ := by simp only [ShortComplex.map, F.map_comp, Category.assoc])

/-- First component of the row comparison is the original native cokernel comparison. -/
@[simp]
lemma cokernelCompCoefficientIso_hom_τ₁ :
    (cokernelCompCoefficientIso F f g).hom.τ₁ = (PreservesCokernel.iso F f).hom := rfl

/-- Middle component of the row comparison retains the original functor composition identity. -/
@[simp]
lemma cokernelCompCoefficientIso_hom_τ₂ :
    (cokernelCompCoefficientIso F f g).hom.τ₂ = (cokernelCompCoefficientMiddleIso F f g).hom := rfl

/-- Third component of the row comparison is the original native cokernel comparison. -/
@[simp]
lemma cokernelCompCoefficientIso_hom_τ₃ :
    (cokernelCompCoefficientIso F f g).hom.τ₃ = (PreservesCokernel.iso F g).hom := rfl

/-- Monicity of the actual mapped second arrow gives short exactness of the mapped original row. -/
theorem cokernelCompCoefficientIso_shortExact [Mono (F.map g)] :
    ((cokernelCompShortComplex f g).map F).ShortExact :=
  ShortComplex.shortExact_of_iso (cokernelCompCoefficientIso F f g).symm
    (cokernelCompShortComplex_shortExact (F.map f) (F.map g))

/-- The actual mapped obstruction is the sharp short-exactness criterion for this image row. -/
theorem cokernelCompCoefficientIso_shortExact_iff :
    ((cokernelCompShortComplex f g).map F).ShortExact ↔
      kernelCokernelCompObstruction (F.map f) (F.map g) = 0 := by
  constructor
  · intro h
    exact (cokernelCompShortComplex_shortExact_iff_obstruction (F.map f) (F.map g)).mp
      (ShortComplex.shortExact_of_iso (cokernelCompCoefficientIso F f g) h)
  · intro h
    exact ShortComplex.shortExact_of_iso (cokernelCompCoefficientIso F f g).symm
      ((cokernelCompShortComplex_shortExact_iff_obstruction (F.map f) (F.map g)).mpr h)

end Composite

end CategoryTheory
