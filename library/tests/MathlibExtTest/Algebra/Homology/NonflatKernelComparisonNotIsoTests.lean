/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NonflatCokernelComparisonKernelContrastTests
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Actual nonflat kernel comparison fails while cokernel comparison is invertible

For original integral f=×2 and E=extendScalars(ℤ→ZMod2), original f is
mono and its kernel inclusion is zero. Native kernelComparison f E followed
by the inclusion of ker(Ef) is E(ι_f)=0. If that actual comparison were
an isomorphism, ker(Ef)'s inclusion would be zero and Ef mono, contrary to
its original nonzero tensor witness. Thus the same native coefficient has an
invertible cokernel comparison and a noninvertible kernel comparison, with no
expected model or nonflatness outcome premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonflatKernelComparisonNotIso

open MathlibExtTest.SourceReindexNonflatCoefficientBoundary
open MathlibExtTest.NonflatCokernelComparisonKernelContrast

/-- **The original integral two map is monic in its actual ModuleCat category.**
For f=ofHom u on original ℤ, actual arithmetic gives u_injective. Native
ModuleCat.mono_iff_injective therefore earns Mono f; no target coefficient
preservation or expected zero-kernel result is assumed.

Source: derived here.
-/
instance original_f_mono : Mono f := (ModuleCat.mono_iff_injective f).mpr u_injective

/-- **The actual original kernel comparison factors through zero kernel inclusion.**
For original f mono, native kernel.ι f=0. Its E-image is zero, so native
kernelComparison f E followed by ker(Ef)'s actual inclusion is zero by the
original comparison characteristic. This uses actual original kernels and
requires no expected kernel model or coefficient exactness premise.

Source: derived here.
-/
theorem original_kernelComparison_comp_inclusion_zero :
    kernelComparison f E ≫ kernel.ι (E.map f) = 0 := by
  rw [kernelComparison_comp_ι, kernel.ι_of_mono, E.map_zero]

/-- **The actual nonflat kernel comparison is not an isomorphism.**
If κker_E were invertible, its original composition with ker(Ef)'s inclusion
being zero would force that inclusion zero by native epi cancellation.
Native abelian zero-kernel inclusion then makes Ef mono, contradicting the
actual nonzero tensor witness. No expected comparison failure is assumed.

Source: derived here.
-/
theorem original_kernelComparison_not_isIso : ¬ IsIso (kernelComparison f E) := by
  intro h
  letI := h
  have hz : kernel.ι (E.map f) = 0 :=
    (comp_eq_zero_iff_of_epi (kernelComparison f E)).mp
      original_kernelComparison_comp_inclusion_zero
  have hm : Mono (E.map f) := Abelian.mono_of_kernel_ι_eq_zero hz
  exact original_image_not_mono hm

/-- **The same actual coefficient has opposite kernel/cokernel comparison behavior.**
For original f=×2 and actual E, native cokernelComparison f E is an
isomorphism by the genuine left-adjoint coefficient structure, while the native
kernelComparison f E is not. This retains actual comparison objects and
original map order, preventing an unearned kernel conclusion from cokernel preservation.

Source: derived here.
-/
theorem actual_kernel_cokernel_comparison_asymmetry :
    IsIso (cokernelComparison f E) ∧ ¬ IsIso (kernelComparison f E) :=
  ⟨inferInstance, original_kernelComparison_not_isIso⟩

end MathlibExtTest.NonflatKernelComparisonNotIso
