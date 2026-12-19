/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Composition of the native global homology-preservation class

Successive zero-preserving functors preserving kernels and cokernels preserve
homology under composition. For each original arrow, an arbitrary supplied
limit kernel fork or colimit cokernel cofork is mapped twice by the native
preservation constructors. Its actual twice-mapped fork is the composite image.

The result is an instance of the existing `Functor.PreservesHomology` class,
not a separate kernel-comparison theorem or a homology factory. No hypothesis
that all original kernels or cokernels exist is needed. The existing actual
canonical comparison-composition theorem is reused by consumers separately.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor.NativePreservesHomologyComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]

/-- Two successive zero-preserving functors preserving native homology also
preserve native homology as a composite. The actual preserved kernel fork and
cokernel cofork for each supplied original (co)limit are mapped twice. Native
mapped-fork equivalences identify those data with the composite images, with
independent category worlds and no finite-exactness or existence hypothesis. -/
instance preservesHomology_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [F.PreservesHomology] [G.PreservesHomology] : (F ⋙ G).PreservesHomology where
  preservesKernels {X Y} f := by
    letI : PreservesLimit (parallelPair f 0) F :=
      Functor.PreservesHomology.preservesKernel F f
    letI : PreservesLimit (parallelPair (F.map f) 0) G :=
      Functor.PreservesHomology.preservesKernel G (F.map f)
    refine { preserves := ?_ }
    intro c hc
    exact ⟨(KernelFork.isLimitMapConeEquiv c (F ⋙ G)).symm
      (KernelFork.mapIsLimit (KernelFork.map c F) (KernelFork.mapIsLimit c hc F) G)⟩
  preservesCokernels {X Y} f := by
    letI : PreservesColimit (parallelPair f 0) F :=
      Functor.PreservesHomology.preservesCokernel F f
    letI : PreservesColimit (parallelPair (F.map f) 0) G :=
      Functor.PreservesHomology.preservesCokernel G (F.map f)
    refine { preserves := ?_ }
    intro c hc
    exact ⟨(CokernelCofork.isColimitMapCoconeEquiv c (F ⋙ G)).symm
      (CokernelCofork.mapIsColimit (CokernelCofork.map c F)
        (CokernelCofork.mapIsColimit c hc F) G)⟩

end CategoryTheory.Functor.NativePreservesHomologyComposition
