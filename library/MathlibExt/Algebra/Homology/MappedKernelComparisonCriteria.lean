/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MappedKernelShortComplex

/-!
# Two conditions for kernel preservation

The native kernel comparison is an isomorphism exactly when the mapped
kernel inclusion is monic and the mapped kernel row is exact. The latter
condition is equivalent to vanishing of its homology. For an epimorphism
in an abelian source category, preservation of the original cokernel row
already gives exactness, leaving monicity as the remaining condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) [HasKernel f]

/-- Kernel comparison is invertible exactly when its two mapped-row conditions hold. -/
theorem isIso_kernelComparison_iff_mappedKernel :
    IsIso (kernelComparison f F) ↔
      Mono (F.map (kernel.ι f)) ∧ (F.mappedKernelShortComplex f).Exact := by
  constructor
  · intro h
    letI := h
    exact ⟨(F.mappedKernel_mono_iff_comparison f).2 inferInstance,
      (F.mappedKernel_exact_iff_epi_comparison f).2 inferInstance⟩
  · rintro ⟨hm, he⟩
    letI := (F.mappedKernel_mono_iff_comparison f).1 hm
    letI := (F.mappedKernel_exact_iff_epi_comparison f).1 he
    exact isIso_of_mono_of_epi (kernelComparison f F)

/-- The same criterion can be stated using the mapped row's homology. -/
theorem isIso_kernelComparison_iff_mono_and_homology :
    IsIso (kernelComparison f F) ↔ Mono (F.map (kernel.ι f)) ∧
      IsZero (F.mappedKernelShortComplex f).homology := by
  rw [F.isIso_kernelComparison_iff_mappedKernel f,
    (F.mappedKernelShortComplex f).exact_iff_isZero_homology]

/-- Preservation of this kernel is characterized by the two mapped-row conditions. -/
theorem preservesKernel_iff_mappedKernel :
    PreservesLimit (parallelPair f 0) F ↔
      Mono (F.map (kernel.ι f)) ∧ (F.mappedKernelShortComplex f).Exact := by
  constructor
  · intro h
    letI := h
    exact (F.isIso_kernelComparison_iff_mappedKernel f).1 inferInstance
  · intro h
    letI := (F.isIso_kernelComparison_iff_mappedKernel f).2 h
    exact PreservesKernel.of_iso_comparison F f

/-- A nonzero mapped-row homology is a concrete obstruction to preservation of the kernel. -/
theorem not_preservesKernel_of_homology_not_isZero
    (h : ¬IsZero (F.mappedKernelShortComplex f).homology) :
    ¬PreservesLimit (parallelPair f 0) F := by
  intro hp
  have he := (F.preservesKernel_iff_mappedKernel f).1 hp
  exact h ((F.mappedKernelShortComplex f).exact_iff_isZero_homology.1 he.2)

section AbelianSource

variable {A : Type uC} [Category.{vC} A] [Abelian A]
  (L : A ⥤ D) [L.PreservesZeroMorphisms] {U V : A} (g : U ⟶ V) [Epi g]
  [PreservesColimit (parallelPair (kernel.ι g) 0) L]

/-- Right-exact transport of an epimorphism's kernel row makes its kernel comparison epic. -/
theorem epi_kernelComparison_of_epi_of_preservesCokernel : Epi (kernelComparison g L) := by
  have he : (L.mappedKernelShortComplex g).Exact := by
    simpa only [mappedKernelShortComplex, ShortComplex.kernelSequence,
      ShortComplex.map, ShortComplex.mk] using
      (ShortComplex.kernelSequence_exact g).map_of_epi_of_preservesCokernel L
        inferInstance inferInstance
  exact (L.mappedKernel_exact_iff_epi_comparison g).1 he

/-- For this right-exact transport, kernel preservation reduces
to monicity of the mapped inclusion. -/
theorem isIso_kernelComparison_of_epi_iff_mono :
    IsIso (kernelComparison g L) ↔ Mono (L.map (kernel.ι g)) := by
  constructor
  · intro h
    exact ((L.isIso_kernelComparison_iff_mappedKernel g).1 h).1
  · intro h
    letI := (L.mappedKernel_mono_iff_comparison g).1 h
    letI := L.epi_kernelComparison_of_epi_of_preservesCokernel g
    exact isIso_of_mono_of_epi (kernelComparison g L)

/-- Homology of the mapped kernel row vanishes under this right-exact epimorphism transport. -/
theorem mappedKernel_homology_isZero_of_epi_of_preservesCokernel :
    IsZero (L.mappedKernelShortComplex g).homology :=
  (L.mappedKernel_homology_isZero_iff_epi_comparison g).2
    (L.epi_kernelComparison_of_epi_of_preservesCokernel g)

end AbelianSource

end CategoryTheory.Functor
