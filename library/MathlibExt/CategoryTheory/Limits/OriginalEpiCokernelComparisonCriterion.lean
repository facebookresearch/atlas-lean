/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelComparisonEpiObstruction

/-!
# Original epimorphism preservation and exact native cokernel comparison criteria

For an original epi f and zero-preserving F:C→D, original coker(f) is zero
and F sends its zero identity to zero. Native comparison κ:coker(Ff)→F(coker f)
is mono only if F(f) is epi. Conversely when F(f) is epi, its actual
cokernel is zero and κ is an isomorphism between zero objects. Thus native
comparison monicity or invertibility exactly characterizes preservation of this
original epi, without expected cokernel models or arbitrary right-exactness premises.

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
  {X Y : C} (f : X ⟶ Y) [Epi f] [HasCokernel f]

/-- **A zero-preserving coefficient sends the original zero cokernel of an epi to zero.**
For original f epi, native coker(f) is zero. Map its original identity-zero
equation through F, then F.map_id and F.map_zero yield id_F(coker f)=0.
This earns the actual coefficient image zero object without expected cokernel
preservation or model comparison outcomes.

Source: derived here.
-/
theorem isZero_image_original_epi_cokernel : IsZero (F.obj (cokernel f)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← F.map_id]
  have h0 : 𝟙 (cokernel f) = 0 := (IsZero.iff_id_eq_zero _).mp (isZero_cokernel_of_epi f)
  rw [h0, F.map_zero]

/-- **A preserved original epi makes its actual native cokernel comparison invertible.**
For f epi and F(f) epi, both actual coker(Ff) and F(coker f) are zero.
Native κ is therefore invertible by the zero-source/target characterization,
with no assumed cokernel preservation or expected comparison isomorphism premise.

Source: derived here.
-/
theorem isIso_cokernelComparison_of_original_epi [Epi (F.map f)] :
    IsIso (cokernelComparison f F) := by
  have h0 : IsZero (cokernel (F.map f)) := isZero_cokernel_of_epi (F.map f)
  have h1 : IsZero (F.obj (cokernel f)) := isZero_image_original_epi_cokernel F f
  rw [h0.eq_zero_of_src (cokernelComparison f F)]
  exact (isIsoZero_iff_source_target_isZero _ _).mpr ⟨h0,h1⟩

/-- **Native comparison monicity exactly characterizes preservation of an original epi.**
For original epi f, mono κ forces zero cokernel projection of F(f), hence
F(f) epi. Conversely the image epi makes κ invertible between actual zero
objects and therefore mono. This is a particular-arrow criterion with no
expected model, full coefficient exactness or desired preservation conclusion as input.

Source: derived here.
-/
theorem mono_cokernelComparison_iff_epi_map :
    Mono (cokernelComparison f F) ↔ Epi (F.map f) := by
  constructor
  · intro h
    letI := h
    exact epi_map_of_mono_cokernelComparison F f
  · intro h
    letI := h
    letI := isIso_cokernelComparison_of_original_epi F f
    infer_instance

/-- **Native comparison invertibility exactly characterizes preservation of an original epi.**
For f epi, native κ Iso implies mono and then image epi by the actual
zero-projection criterion. Conversely image epi gives both native comparison
endpoints zero and κ Iso. No target cokernel model or expected exactness
outcome is supplied in this original-arrow result.

Source: derived here.
-/
theorem isIso_cokernelComparison_iff_epi_map :
    IsIso (cokernelComparison f F) ↔ Epi (F.map f) := by
  constructor
  · intro h
    letI := h
    exact epi_map_of_mono_cokernelComparison F f
  · intro h
    letI := h
    exact isIso_cokernelComparison_of_original_epi F f

end CategoryTheory.Limits
