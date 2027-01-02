/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelCompNaturality
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelCompSign
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompCoefficientNaturality
public import Mathlib.CategoryTheory.Whiskering

/-!
# Selective coefficient comparison of the entire native six-term sequence

Preservation of the original three kernels and three cokernels gives six native
comparison isomorphisms. The five adjacent squares retain the original maps.
The connecting square uses precisely negation of the actual kernel-to-cokernel
obstruction. Original commuting squares are natural for the entire comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory

open Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
  [PreservesLimit (parallelPair f 0) F]
  [PreservesLimit (parallelPair g 0) F]
  [PreservesLimit (parallelPair (f ≫ g) 0) F]
  [PreservesColimit (parallelPair f 0) F]
  [PreservesColimit (parallelPair g 0) F]
  [PreservesColimit (parallelPair (f ≫ g) 0) F]

/-- The six native coefficient components are earned from the specified original kernels/cokernels. -/
def kernelCokernelCompCoefficientIsoApp (i : Fin 6) :
    (kernelCokernelCompSequence f g ⋙ F).obj i ≅
      (kernelCokernelCompSequence (F.map f) (F.map g)).obj i := by
  refine Fin.cases (n := 5) ?_ ?_ i
  · change F.obj (kernel f) ≅ kernel (F.map f)
    exact PreservesKernel.iso F f
  · intro i
    refine Fin.cases (n := 4) ?_ ?_ i
    · change F.obj (kernel (f ≫ g)) ≅ kernel (F.map f ≫ F.map g)
      exact kernelCompCoefficientMiddleIso F f g
    · intro i
      refine Fin.cases (n := 3) ?_ ?_ i
      · change F.obj (kernel g) ≅ kernel (F.map g)
        exact PreservesKernel.iso F g
      · intro i
        refine Fin.cases (n := 2) ?_ ?_ i
        · change F.obj (cokernel f) ≅ cokernel (F.map f)
          exact PreservesCokernel.iso F f
        · intro i
          refine Fin.cases (n := 1) ?_ ?_ i
          · change F.obj (cokernel (f ≫ g)) ≅ cokernel (F.map f ≫ F.map g)
            exact cokernelCompCoefficientMiddleIso F f g
          · intro i
            refine Fin.cases (n := 0) ?_ ?_ i
            · change F.obj (cokernel g) ≅ cokernel (F.map g)
              exact PreservesCokernel.iso F g
            · intro i
              exact Fin.elim0 i

/-- The intrinsic sign condition assembles the six components into the actual native sequence iso. -/
def kernelCokernelCompCoefficientIso
    (hneg : F.map (-kernelCokernelCompObstruction f g) =
      -F.map (kernelCokernelCompObstruction f g)) :
    kernelCokernelCompSequence f g ⋙ F ≅ kernelCokernelCompSequence (F.map f) (F.map g) :=
  ComposableArrows.isoMk (kernelCokernelCompCoefficientIsoApp F f g) (by
    intro i hi
    interval_cases i
    · change F.map ((kernelCompShortComplex f g).f) ≫
          (kernelCompCoefficientMiddleIso F f g).hom =
        (PreservesKernel.iso F f).hom ≫ (kernelCompShortComplex (F.map f) (F.map g)).f
      exact (kernelCompCoefficientIso F f g).hom.comm₁₂.symm
    · change F.map ((kernelCompShortComplex f g).g) ≫ (PreservesKernel.iso F g).hom =
        (kernelCompCoefficientMiddleIso F f g).hom ≫
          (kernelCompShortComplex (F.map f) (F.map g)).g
      exact (kernelCompCoefficientIso F f g).hom.comm₂₃.symm
    · change F.map (kernelCokernelCompSequence.δ f g) ≫ (PreservesCokernel.iso F f).hom =
        (PreservesKernel.iso F g).hom ≫ kernelCokernelCompSequence.δ (F.map f) (F.map g)
      exact (kernelCokernelCompSequence_delta_coefficients F f g hneg).symm
    · change F.map ((cokernelCompShortComplex f g).f) ≫
          (cokernelCompCoefficientMiddleIso F f g).hom =
        (PreservesCokernel.iso F f).hom ≫ (cokernelCompShortComplex (F.map f) (F.map g)).f
      exact (cokernelCompCoefficientIso F f g).hom.comm₁₂.symm
    · change F.map ((cokernelCompShortComplex f g).g) ≫ (PreservesCokernel.iso F g).hom =
        (cokernelCompCoefficientMiddleIso F f g).hom ≫
          (cokernelCompShortComplex (F.map f) (F.map g)).g
      exact (cokernelCompCoefficientIso F f g).hom.comm₂₃.symm)

/-- Every native coefficient component is its original displayed preserved-kernel/cokernel iso. -/
@[simp]
lemma kernelCokernelCompCoefficientIso_hom_app
    (hneg : F.map (-kernelCokernelCompObstruction f g) =
      -F.map (kernelCokernelCompObstruction f g)) (i : Fin 6) :
    (kernelCokernelCompCoefficientIso F f g hneg).hom.app i =
      (kernelCokernelCompCoefficientIsoApp F f g i).hom := rfl

/-- Additivity supplies the intrinsic sign condition for the entire native coefficient comparison. -/
def kernelCokernelCompCoefficientIsoOfAdditive [F.Additive] :
    kernelCokernelCompSequence f g ⋙ F ≅ kernelCokernelCompSequence (F.map f) (F.map g) :=
  kernelCokernelCompCoefficientIso F f g (by simp only [Functor.map_neg])

section Naturality

variable {X' Y' Z' : C} (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
  [PreservesLimit (parallelPair f' 0) F]
  [PreservesLimit (parallelPair g' 0) F]
  [PreservesLimit (parallelPair (f' ≫ g') 0) F]
  [PreservesColimit (parallelPair f' 0) F]
  [PreservesColimit (parallelPair g' 0) F]
  [PreservesColimit (parallelPair (f' ≫ g') 0) F]

/-- Original commuting squares commute with the entire native coefficient comparison. -/
theorem kernelCokernelCompCoefficientIso_naturality
    (hneg : F.map (-kernelCokernelCompObstruction f g) =
      -F.map (kernelCokernelCompObstruction f g))
    (hneg' : F.map (-kernelCokernelCompObstruction f' g') =
      -F.map (kernelCokernelCompObstruction f' g'))
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    Functor.whiskerRight (kernelCokernelCompSequenceMap a b c hf hg) F ≫
        (kernelCokernelCompCoefficientIso F f' g' hneg').hom =
      (kernelCokernelCompCoefficientIso F f g hneg).hom ≫
        kernelCokernelCompSequenceMap (F.map a) (F.map b) (F.map c)
          (by rw [← F.map_comp, hf, F.map_comp])
          (by rw [← F.map_comp, hg, F.map_comp]) := by
  let hfF : F.map f ≫ F.map b = F.map a ≫ F.map f' := by
    rw [← F.map_comp, hf, F.map_comp]
  let hgF : F.map g ≫ F.map c = F.map b ≫ F.map g' := by
    rw [← F.map_comp, hg, F.map_comp]
  let kernelLeft :=
    F.mapShortComplex.map (kernelCompShortComplexMap a b c hf hg) ≫
      (kernelCompCoefficientIso F f' g').hom
  let kernelRight := (kernelCompCoefficientIso F f g).hom ≫
    kernelCompShortComplexMap (F.map a) (F.map b) (F.map c) hfF hgF
  let cokernelLeft :=
    F.mapShortComplex.map (cokernelCompShortComplexMap a b c hf hg) ≫
      (cokernelCompCoefficientIso F f' g').hom
  let cokernelRight := (cokernelCompCoefficientIso F f g).hom ≫
    cokernelCompShortComplexMap (F.map a) (F.map b) (F.map c) hfF hgF
  have kernel_naturality : kernelLeft = kernelRight :=
    kernelCompCoefficientIso_naturality F f g f' g' a b c hf hg
  have cokernel_naturality : cokernelLeft = cokernelRight :=
    cokernelCompCoefficientIso_naturality F f g f' g' a b c hf hg
  apply ComposableArrows.hom_ext₅
  · change ShortComplex.Hom.τ₁ kernelLeft = ShortComplex.Hom.τ₁ kernelRight
    exact congrArg
      (fun s : (kernelCompShortComplex f g).map F ⟶
        kernelCompShortComplex (F.map f') (F.map g') => s.τ₁) kernel_naturality
  · change ShortComplex.Hom.τ₂ kernelLeft = ShortComplex.Hom.τ₂ kernelRight
    exact congrArg
      (fun s : (kernelCompShortComplex f g).map F ⟶
        kernelCompShortComplex (F.map f') (F.map g') => s.τ₂) kernel_naturality
  · change ShortComplex.Hom.τ₃ kernelLeft = ShortComplex.Hom.τ₃ kernelRight
    exact congrArg
      (fun s : (kernelCompShortComplex f g).map F ⟶
        kernelCompShortComplex (F.map f') (F.map g') => s.τ₃) kernel_naturality
  · change ShortComplex.Hom.τ₁ cokernelLeft = ShortComplex.Hom.τ₁ cokernelRight
    exact congrArg
      (fun s : (cokernelCompShortComplex f g).map F ⟶
        cokernelCompShortComplex (F.map f') (F.map g') => s.τ₁) cokernel_naturality
  · change ShortComplex.Hom.τ₂ cokernelLeft = ShortComplex.Hom.τ₂ cokernelRight
    exact congrArg
      (fun s : (cokernelCompShortComplex f g).map F ⟶
        cokernelCompShortComplex (F.map f') (F.map g') => s.τ₂) cokernel_naturality
  · change ShortComplex.Hom.τ₃ cokernelLeft = ShortComplex.Hom.τ₃ cokernelRight
    exact congrArg
      (fun s : (cokernelCompShortComplex f g).map F ⟶
        cokernelCompShortComplex (F.map f') (F.map g') => s.τ₃) cokernel_naturality

end Naturality

end CategoryTheory
