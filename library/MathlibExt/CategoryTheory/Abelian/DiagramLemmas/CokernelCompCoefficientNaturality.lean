/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompCoefficients

/-!
# Naturality of selective cokernel-row coefficient transport

Original pairs of commuting squares retain all three component maps through
the native cokernel coefficient comparison. Preservation is required only for
the original three cokernels at the source and target pairs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory

open Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y Z X' Y' Z' : C}
  (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
  [PreservesColimit (parallelPair f 0) F]
  [PreservesColimit (parallelPair g 0) F]
  [PreservesColimit (parallelPair (f ≫ g) 0) F]
  [PreservesColimit (parallelPair f' 0) F]
  [PreservesColimit (parallelPair g' 0) F]
  [PreservesColimit (parallelPair (f' ≫ g') 0) F]

/-- Original cokernel-row squares commute with the complete native coefficient comparison. -/
theorem cokernelCompCoefficientIso_naturality (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    (F.mapShortComplex).map (cokernelCompShortComplexMap a b c hf hg) ≫
        (cokernelCompCoefficientIso F f' g').hom =
      (cokernelCompCoefficientIso F f g).hom ≫
        cokernelCompShortComplexMap (F.map a) (F.map b) (F.map c)
          (by rw [← F.map_comp, hf, F.map_comp])
          (by rw [← F.map_comp, hg, F.map_comp]) := by
  let hfF : F.map f ≫ F.map b = F.map a ≫ F.map f' := by
    rw [← F.map_comp, hf, F.map_comp]
  let hgF : F.map g ≫ F.map c = F.map b ≫ F.map g' := by
    rw [← F.map_comp, hg, F.map_comp]
  apply ShortComplex.Hom.ext
  · change F.map (cokernel.map f f' a b hf) ≫ (PreservesCokernel.iso F f').hom =
      (PreservesCokernel.iso F f).hom ≫
        cokernel.map (F.map f) (F.map f') (F.map a) (F.map b) hfF
    exact cokernelCompCoefficientIso_naturality_column F f f' a b hf
  · let w : (f ≫ g) ≫ c = a ≫ (f' ≫ g') := kernelCompCompositeSquare a b c hf hg
    let wF : (F.map f ≫ F.map g) ≫ F.map c = F.map a ≫ (F.map f' ≫ F.map g') :=
      kernelCompCompositeSquare (F.map a) (F.map b) (F.map c) hfF hgF
    change F.map (cokernel.map (f ≫ g) (f' ≫ g') a c w) ≫
        (cokernelCompCoefficientMiddleIso F f' g').hom =
      (cokernelCompCoefficientMiddleIso F f g).hom ≫
        cokernel.map (F.map f ≫ F.map g) (F.map f' ≫ F.map g') (F.map a) (F.map c) wF
    haveI := cokernelCompCoefficientMap_π_epi F (f ≫ g)
    apply (cancel_epi (F.map (cokernel.π (f ≫ g)))).mp
    calc
      _ = F.map (cokernel.π (f ≫ g) ≫ cokernel.map (f ≫ g) (f' ≫ g') a c w) ≫
          (cokernelCompCoefficientMiddleIso F f' g').hom := by
        rw [F.map_comp, Category.assoc]
      _ = F.map (c ≫ cokernel.π (f' ≫ g')) ≫
          (cokernelCompCoefficientMiddleIso F f' g').hom := by simp [cokernel.map]
      _ = F.map c ≫ (F.map (cokernel.π (f' ≫ g')) ≫
          (cokernelCompCoefficientMiddleIso F f' g').hom) := by
        rw [F.map_comp, Category.assoc]
      _ = F.map c ≫ cokernel.π (F.map f' ≫ F.map g') := by
        rw [cokernelCompCoefficientMiddleIso_map_π_hom]
      _ = _ := by
        rw [← Category.assoc, cokernelCompCoefficientMiddleIso_map_π_hom]
        simp [cokernel.map]
  · change F.map (cokernel.map g g' b c hg) ≫ (PreservesCokernel.iso F g').hom =
      (PreservesCokernel.iso F g).hom ≫
        cokernel.map (F.map g) (F.map g') (F.map b) (F.map c) hgF
    exact cokernelCompCoefficientIso_naturality_column F g g' b c hg

end CategoryTheory
