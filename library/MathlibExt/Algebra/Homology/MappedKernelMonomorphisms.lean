/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MappedKernelComparisonCriteria
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Kernel-comparison errors at monomorphisms

A monomorphism has zero kernel, and a zero-preserving coefficient functor
sends that kernel to a zero object. The kernel comparison is therefore
zero, and its cokernel is the kernel of the mapped morphism. Preservation
of this kernel is equivalent to monicity of the mapped morphism. A
nonzero mapped source with zero mapped morphism gives nonzero mapped-row
homology, providing a direct coefficient-change failure criterion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) [HasKernel f] [Mono f]

/-- The coefficient image of the kernel of a monomorphism is a zero object. -/
theorem mappedKernelSource_isZero_of_mono : IsZero (F.obj (kernel f)) :=
  F.map_isZero (isZero_kernel_of_mono f)

/-- The native kernel comparison of a monomorphism is a zero morphism. -/
theorem kernelComparison_eq_zero_of_mono : kernelComparison f F = 0 :=
  (F.mappedKernelSource_isZero_of_mono f).eq_zero_of_src _

/-- Its comparison is monic because its source is zero. -/
theorem mono_kernelComparison_of_mono : Mono (kernelComparison f F) :=
  (F.mappedKernelSource_isZero_of_mono f).mono _

/-- The mapped-row homology of a monomorphism is the kernel of the mapped morphism. -/
def mappedKernelHomologyIso_of_mono :
    (F.mappedKernelShortComplex f).homology ≅ kernel (F.map f) :=
  F.mappedKernelHomologyIso f ≪≫
    cokernelIsoOfEq (F.kernelComparison_eq_zero_of_mono f) ≪≫ cokernelZeroIsoTarget

/-- The first map of the mapped kernel row is zero at a monomorphism. -/
theorem mappedKernel_f_eq_zero_of_mono :
    (F.mappedKernelShortComplex f).f = 0 :=
  (F.mappedKernelSource_isZero_of_mono f).eq_zero_of_src _

/-- Homology vanishes exactly when the mapped monomorphism remains monic. -/
theorem mappedKernel_homology_isZero_iff_mono_map :
    IsZero (F.mappedKernelShortComplex f).homology ↔ Mono (F.map f) := by
  rw [← (F.mappedKernelShortComplex f).exact_iff_isZero_homology]
  exact (F.mappedKernelShortComplex f).exact_iff_mono
    (F.mappedKernel_f_eq_zero_of_mono f)

/-- Preserving the kernel of a monomorphism is equivalent to preserving its monicity. -/
theorem preservesKernel_at_mono_iff_mono_map :
    PreservesLimit (parallelPair f 0) F ↔ Mono (F.map f) := by
  have hm : Mono (F.map (kernel.ι f)) :=
    (F.mappedKernelSource_isZero_of_mono f).mono _
  constructor
  · intro h
    have he := (F.preservesKernel_iff_mappedKernel f).1 h
    exact ((F.mappedKernelShortComplex f).exact_iff_mono
      (F.mappedKernel_f_eq_zero_of_mono f)).1 he.2
  · intro h
    apply (F.preservesKernel_iff_mappedKernel f).2
    exact ⟨hm, ((F.mappedKernelShortComplex f).exact_iff_mono
      (F.mappedKernel_f_eq_zero_of_mono f)).2 h⟩

/-- A nonzero mapped source whose mapped morphism is zero has nonzero kernel-row homology. -/
theorem mappedKernel_homology_not_isZero_of_zero_map
    (hf : F.map f = 0) (hX : ¬IsZero (F.obj X)) :
    ¬IsZero (F.mappedKernelShortComplex f).homology := by
  intro h
  have he := (F.mappedKernelShortComplex f).exact_iff_isZero_homology.2 h
  exact hX (he.isZero_X₂ (F.mappedKernel_f_eq_zero_of_mono f) hf)

/-- The same concrete failure prevents preservation of the original kernel. -/
theorem not_preservesKernel_of_mono_zero_map
    (hf : F.map f = 0) (hX : ¬IsZero (F.obj X)) :
    ¬PreservesLimit (parallelPair f 0) F :=
  F.not_preservesKernel_of_homology_not_isZero f
    (F.mappedKernel_homology_not_isZero_of_zero_map f hf hX)

end CategoryTheory.Functor
