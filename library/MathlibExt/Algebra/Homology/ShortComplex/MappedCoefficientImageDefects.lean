/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MappedCoefficientDefectNaturality

/-!
# Image-inclusion and image-projection forms of coefficient homology defects

For an exact original \(S=(f,g)\), its original cokernel descent factors
through the categorical image inclusion \(\operatorname{im}g\to Z\) by a
native isomorphism \(\operatorname{coker}f\cong\operatorname{im}g\).
The original kernel lift similarly factors through
\(X\to\operatorname{im}f\) and the native image-kernel isomorphism.

Thus preservation of the individual cokernel of \(f\) identifies mapped
homology with the kernel of the mapped original image inclusion. Preservation
of the individual kernel of \(g\) identifies it with the cokernel of the mapped
original image projection. These test actual source monomorphisms and
epimorphisms after application of the coefficient functor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

private def sourceCokernelImageIso (S : ShortComplex C) (hS : S.Exact) :
    cokernel S.f ≅ image S.g :=
  (cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.isColimitImage

private theorem sourceCokernelImageIso_projection (S : ShortComplex C) (hS : S.Exact) :
    cokernel.π S.f ≫ (sourceCokernelImageIso S hS).hom = factorThruImage S.g :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

private theorem sourceCokernelImageIso_ι (S : ShortComplex C) (hS : S.Exact) :
    (sourceCokernelImageIso S hS).hom ≫ image.ι S.g = coefficientSourceDescent S := by
  apply (cancel_epi (cokernel.π S.f)).mp
  rw [← Category.assoc, sourceCokernelImageIso_projection, image.fac]
  exact (cokernel.π_desc _ _ _).symm

private def sourceImageKernelIso (S : ShortComplex C) (hS : S.Exact) :
    image S.f ≅ kernel S.g := by
  letI := hS.isIso_imageToKernel'
  exact asIso (imageToKernel' S.f S.g S.zero)

private theorem sourceImageKernelIso_ι (S : ShortComplex C) (hS : S.Exact) :
    (sourceImageKernelIso S hS).hom ≫ kernel.ι S.g = image.ι S.f :=
  kernel.lift_ι _ _ _

private theorem sourceImageKernelIso_factor (S : ShortComplex C) (hS : S.Exact) :
    factorThruImage S.f ≫ (sourceImageKernelIso S hS).hom = coefficientSourceLift S := by
  apply (cancel_mono (kernel.ι S.g)).mp
  rw [Category.assoc, sourceImageKernelIso_ι, image.fac]
  exact (kernel.lift_ι _ _ _).symm

/-- **The original image inclusion gives the coefficient right-defect kernel.**
Let \(S=(f,g)\) be exact, and let zero-preserving \(F:C\to D\) preserve the
individual cokernel of \(f\). Then
\(H(S\circ F)\cong\ker(F(\iota_{\operatorname{im}g}))\).
The image object is the original categorical \(\operatorname{im}g\) in \(C\).

Source: derived here. -/
def mappedHomologyImageKernelIso (S : ShortComplex C) (hS : S.Exact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair S.f 0) F] :
    (S.map F).homology ≅ kernel (F.map (image.ι S.g)) :=
  mappedHomologyKernelDefectIso S F ≪≫
    kernel.mapIso _ _ (F.mapIso (sourceCokernelImageIso S hS)) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id, ← F.map_comp, sourceCokernelImageIso_ι])

/-- **The original image projection gives the coefficient left-defect cokernel.**
Let exact \(S=(f,g)\) and zero-preserving \(F\) have preservation of the
individual kernel of \(g\). Then
\(H(S\circ F)\cong\operatorname{coker}(F(q_{\operatorname{im}f}))\).
The projection is the original categorical image projection in \(C\).

Source: derived here. -/
def mappedHomologyImageCokernelIso (S : ShortComplex C) (hS : S.Exact) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F] :
    (S.map F).homology ≅ cokernel (F.map (factorThruImage S.f)) :=
  mappedHomologyCokernelDefectIso S F ≪≫
    cokernel.mapIso _ _ (Iso.refl _) (F.mapIso (sourceImageKernelIso S hS).symm)
      (by
        rw [Iso.refl_hom, Category.id_comp]
        apply (cancel_mono (F.mapIso (sourceImageKernelIso S hS)).hom).mp
        rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
          ← F.map_comp, sourceImageKernelIso_factor])

/-- **Mapped exactness tests the mapped original image inclusion.**
For exact \(S=(f,g)\), if zero-preserving \(F\) preserves the individual
cokernel of \(f\), then \(S\circ F\) is exact exactly when the mapped original
monomorphism \(F(\iota_{\operatorname{im}g})\) is monic.

Source: derived here. -/
theorem mapped_exact_iff_mono_imageInclusion (S : ShortComplex C) (hS : S.Exact)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair S.f 0) F] :
    (S.map F).Exact ↔ Mono (F.map (image.ι S.g)) := by
  rw [mapped_exact_iff_mono_sourceDescent S F]
  have hf : F.map (coefficientSourceDescent S) =
      F.map (sourceCokernelImageIso S hS).hom ≫ F.map (image.ι S.g) := by
    rw [← F.map_comp, sourceCokernelImageIso_ι]
  constructor
  · intro h
    letI := h
    have heq : F.map (image.ι S.g) =
        F.map (sourceCokernelImageIso S hS).inv ≫ F.map (coefficientSourceDescent S) := by
      rw [hf, ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
    rw [heq]
    infer_instance
  · intro h
    letI := h
    rw [hf]
    infer_instance

/-- **Mapped exactness tests the mapped original image projection.**
For exact \(S=(f,g)\), if zero-preserving \(F\) preserves the individual
kernel of \(g\), then \(S\circ F\) is exact exactly when
\(F(q_{\operatorname{im}f})\) is epic.

Source: derived here. -/
theorem mapped_exact_iff_epi_imageProjection (S : ShortComplex C) (hS : S.Exact)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F] :
    (S.map F).Exact ↔ Epi (F.map (factorThruImage S.f)) := by
  rw [mapped_exact_iff_epi_sourceLift S F]
  have hf : F.map (coefficientSourceLift S) =
      F.map (factorThruImage S.f) ≫ F.map (sourceImageKernelIso S hS).hom := by
    rw [← F.map_comp, sourceImageKernelIso_factor]
  constructor
  · intro h
    letI := h
    have heq : F.map (factorThruImage S.f) =
        F.map (coefficientSourceLift S) ≫ F.map (sourceImageKernelIso S hS).inv := by
      rw [hf, Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
    rw [heq]
    infer_instance
  · intro h
    letI := h
    rw [hf]
    infer_instance

/-- **A preserved original image inclusion earns mapped exactness.**
Let \(S\) be exact and let \(F\) preserve the individual cokernel of \(f\).
If the actual mapped original image inclusion is monic, the mapped complex
is exact. The hypothesis concerns this original monomorphism in \(C\).

Source: derived here. -/
theorem mapped_exact_of_mono_imageInclusion (S : ShortComplex C) (hS : S.Exact)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesColimit (parallelPair S.f 0) F]
    [Mono (F.map (image.ι S.g))] : (S.map F).Exact :=
  (mapped_exact_iff_mono_imageInclusion S hS F).mpr inferInstance

/-- **A preserved original image projection earns mapped exactness.**
For exact \(S\), if \(F\) preserves the individual kernel of \(g\) and the
actual mapped original image projection is epic, then \(S\circ F\) is exact.

Source: derived here. -/
theorem mapped_exact_of_epi_imageProjection (S : ShortComplex C) (hS : S.Exact)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F]
    [Epi (F.map (factorThruImage S.f))] : (S.map F).Exact :=
  (mapped_exact_iff_epi_imageProjection S hS F).mpr inferInstance

end CategoryTheory.ShortComplex
