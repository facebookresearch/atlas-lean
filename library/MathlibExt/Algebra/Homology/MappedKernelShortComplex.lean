/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCokernelLiftNaturality
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import MathlibExt.CategoryTheory.Limits.KernelComparisonComposition

/-!
# Homology of a mapped kernel row

For a zero-preserving functor $F$ and a morphism $f:X\to Y$ with a kernel,
the mapped row $F(\ker f)\to F(X)\to F(Y)$ is a short complex. Its homology
is the cokernel of the native kernel comparison $F(\ker f)\to\ker(F(f))$.
The native cycle-kernel isomorphism identifies both projection maps and
the map into cycles. No kernel-preservation hypothesis is imposed on $F$.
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

/-- The original kernel row becomes a short complex after applying a zero-preserving functor. -/
def mappedKernelShortComplex : ShortComplex D where
  X₁ := F.obj (kernel f)
  X₂ := F.obj X
  X₃ := F.obj Y
  f := F.map (kernel.ι f)
  g := F.map f
  zero := by rw [← F.map_comp, kernel.condition, F.map_zero]

local notation "S" => F.mappedKernelShortComplex f

/-- The native left homology data computes homology as the kernel-comparison cokernel. -/
def mappedKernelHomologyIso : S.homology ≅ cokernel (kernelComparison f F) :=
  S.homologyIsoCokernelLift

/-- The native cycle-kernel isomorphism identifies its inclusion in the mapped middle object. -/
@[reassoc]
theorem mappedKernel_cyclesIso_hom_ι :
    S.cyclesIsoKernel.hom ≫ kernel.ι (F.map f) = S.iCycles :=
  kernel.lift_ι _ _ _

/-- The homology isomorphism identifies the homology projection with the comparison cokernel. -/
@[reassoc]
theorem mappedKernelHomologyIso_π :
    S.homologyπ ≫ (F.mappedKernelHomologyIso f).hom =
      S.cyclesIsoKernel.hom ≫ cokernel.π (kernelComparison f F) :=
  S.homologyIsoCokernelLift_π


/-- The inverse homology isomorphism has the corresponding native projection formula. -/
@[reassoc]
theorem mappedKernelHomologyIso_π_inv :
    cokernel.π (kernelComparison f F) ≫ (F.mappedKernelHomologyIso f).inv =
      S.cyclesIsoKernel.inv ≫ S.homologyπ :=
  S.homologyIsoCokernelLift_π_inv


/-- The map into cycles is the kernel comparison after the native cycle-kernel isomorphism. -/
theorem mappedKernel_toCycles_comparison :
    S.toCycles ≫ S.cyclesIsoKernel.hom = kernelComparison f F := by
  apply (cancel_mono (kernel.ι (F.map f))).1
  rw [Category.assoc, mappedKernel_cyclesIso_hom_ι, ShortComplex.toCycles_i,
    kernelComparison_comp_ι]

/-- The first mapped map is monic exactly when the comparison map is monic. -/
theorem mappedKernel_mono_iff_comparison :
    Mono (F.map (kernel.ι f)) ↔ Mono (kernelComparison f F) := by
  constructor
  · intro h
    letI := h
    exact mono_of_mono_fac (kernelComparison_comp_ι f F)
  · intro h
    letI := h
    rw [← kernelComparison_comp_ι f F]
    infer_instance

/-- Exactness of the mapped kernel row is equivalent to epimorphy of its kernel comparison. -/
theorem mappedKernel_exact_iff_epi_comparison :
    S.Exact ↔ Epi (kernelComparison f F) := by
  constructor
  · intro h
    letI := h.epi_toCycles
    rw [← F.mappedKernel_toCycles_comparison f]
    infer_instance
  · intro h
    letI := h
    apply S.exact_iff_epi_toCycles.2
    have ht : S.toCycles = kernelComparison f F ≫ S.cyclesIsoKernel.inv := by
      rw [← F.mappedKernel_toCycles_comparison f, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [ht]
    infer_instance

/-- Homology vanishes exactly when the native kernel comparison is an epimorphism. -/
theorem mappedKernel_homology_isZero_iff_epi_comparison :
    IsZero S.homology ↔ Epi (kernelComparison f F) := by
  rw [← S.exact_iff_isZero_homology, F.mappedKernel_exact_iff_epi_comparison f]

end CategoryTheory.Functor
