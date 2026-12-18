/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.KernelComparisonMonoObstruction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Original monomorphism preservation and native kernel comparison criteria

For an original monomorphism f and zero-preserving F:C→D, both original
ker(f) and any preserved ker(Ff) are zero. Native kernel comparison is epi
only if F(f) is mono. Conversely, when F(f) is mono and F preserves the
original zero kernel object, its actual native comparison is an isomorphism
between zero objects. The actual zero image follows from identity and zero preservation;
no arbitrary kernel-preservation or expected comparison-isomorphism premise is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) [Mono f] [HasKernel f]

/-- **A zero-preserving coefficient sends the actual zero kernel of an original mono to zero.**
For f mono, original ker(f) is zero. Map its identity-zero equation by F,
then native F.map_id and F.map_zero give id_F(ker f)=0. Thus the
actual image is zero without a separately assumed preservation or model outcome.

Source: derived here.
-/
theorem isZero_image_original_mono_kernel : IsZero (F.obj (kernel f)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← F.map_id]
  have h0 : 𝟙 (kernel f) = 0 := (IsZero.iff_id_eq_zero _).mp (isZero_kernel_of_mono f)
  rw [h0, F.map_zero]

/-- **A preserved original zero kernel and a monic image make the native comparison invertible.**
For original mono f, F(ker f) is actually zero by identity/zero preservation, and F(f) is mono. Native image kernel is also zero, so the actual
kernelComparison is an isomorphism between those original zero objects. This
uses an earned image-zero fact, not arbitrary kernel preservation or expected Iso data.

Source: derived here.
-/
theorem isIso_kernelComparison_of_original_mono
    [Mono (F.map f)] :
    IsIso (kernelComparison f F) := by
  have h0 : IsZero (F.obj (kernel f)) := isZero_image_original_mono_kernel F f
  have h1 : IsZero (kernel (F.map f)) := isZero_kernel_of_mono (F.map f)
  rw [h0.eq_zero_of_src (kernelComparison f F)]
  exact (isIsoZero_iff_source_target_isZero _ _).mpr ⟨h0, h1⟩

/-- **With actual original zero-kernel image, native comparison epi is equivalent to image mono.**
For original mono f and its earned zero kernel image, epi κ forces mono F(f)
by the original zero-inclusion criterion. Conversely mono F(f) gives κ Iso
between original zero objects, hence epi. No expected image kernel model or
coefficient left-exactness premise is supplied.

Source: derived here.
-/
theorem epi_kernelComparison_iff_mono_map
    :
    Epi (kernelComparison f F) ↔ Mono (F.map f) := by
  constructor
  · intro h
    letI := h
    exact mono_map_of_epi_kernelComparison F f
  · intro h
    letI := h
    letI := isIso_kernelComparison_of_original_mono F f
    infer_instance

/-- **With actual original zero-kernel image, native comparison Iso is equivalent to image mono.**
For the same original f and its earned zero kernel image, native κ invertibility implies epi and
therefore image monicity; monicity makes both comparison endpoints zero, earning
Iso. This precise criterion retains actual comparison objects without an
expected coefficient-kernel preservation or target-model outcome premise.

Source: derived here.
-/
theorem isIso_kernelComparison_iff_mono_map
    :
    IsIso (kernelComparison f F) ↔ Mono (F.map f) := by
  constructor
  · intro h
    letI := h
    exact mono_map_of_epi_kernelComparison F f
  · intro h
    letI := h
    exact isIso_kernelComparison_of_original_mono F f

end CategoryTheory.Limits
