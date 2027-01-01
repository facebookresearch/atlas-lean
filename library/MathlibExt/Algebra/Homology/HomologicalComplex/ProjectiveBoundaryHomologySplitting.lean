/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesImage
public import MathlibExt.Algebra.Homology.HomologicalComplex.ProjectiveSplitting
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Splitting a complex with projective boundaries and homology

The boundary object at a degree is the kernel of the homology projection.
The boundary-cycle-homology short exact row identifies it with the incoming
image and makes that identification natural in the complex.

Projectivity transfers from these boundary objects to the image of each
differential. `Splitting.ofProjectiveImagesAndHomology` uses those witnesses
and projective homology to split the complex.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} (K : HomologicalComplex C c)

/-- The native kernel of the homology projection is the actual incoming image. -/
def boundaryKernelIso (i : ι) :
    kernel (K.homologyπ i) ≅ Abelian.image (K.d (c.prev i) i) :=
  limit.isoLimitCone
    { cone := KernelFork.ofι (boundaryCyclesMap K (c.prev i) i)
        (boundaryCyclesMap_homologyπ K (c.prev i) i)
      isLimit := (boundariesCyclesHomologySequence_shortExact K (c.prev i) i rfl).fIsKernel }

/-- The kernel chart retains the original boundary inclusion into cycles. -/
@[reassoc] theorem boundaryKernelIso_hom_boundaryCyclesMap (i : ι) :
    (K.boundaryKernelIso i).hom ≫ boundaryCyclesMap K (c.prev i) i =
      kernel.ι (K.homologyπ i) :=
  limit.isoLimitCone_hom_π _ WalkingParallelPair.zero

/-- The inverse chart retains the same original cycles inclusion. -/
@[reassoc] theorem boundaryKernelIso_inv_kernel_ι (i : ι) :
    (K.boundaryKernelIso i).inv ≫ kernel.ι (K.homologyπ i) =
      boundaryCyclesMap K (c.prev i) i :=
  limit.isoLimitCone_inv_π _ WalkingParallelPair.zero

/-- Projectivity of the original boundary kernel gives projectivity of the incoming image. -/
theorem projective_incomingImage_of_boundaryKernel (i : ι)
    (hB : Projective (kernel (K.homologyπ i))) :
    Projective (Abelian.image (K.d (c.prev i) i)) :=
  Projective.of_iso (K.boundaryKernelIso i) hB

/-- Original chain maps retain the canonical kernel-to-boundary-image chart. -/
@[reassoc] theorem boundaryKernelIso_naturality {L : HomologicalComplex C c}
    (φ : K ⟶ L) (i : ι) :
    kernel.map (K.homologyπ i) (L.homologyπ i) (cyclesMap φ i) (homologyMap φ i)
        (homologyπ_naturality φ i) ≫ (L.boundaryKernelIso i).hom =
      (K.boundaryKernelIso i).hom ≫
        ((boundariesCyclesHomologySequenceFunctor (C := C) (c := c) (c.prev i) i).map φ).τ₁ := by
  let m : Abelian.image (K.d (c.prev i) i) ⟶ Abelian.image (L.d (c.prev i) i) :=
    ((boundariesCyclesHomologySequenceFunctor (C := C) (c := c) (c.prev i) i).map φ).τ₁
  letI : Mono (boundaryCyclesMap L (c.prev i) i) :=
    (boundariesCyclesHomologySequence_shortExact L (c.prev i) i rfl).mono_f
  have hrow : boundaryCyclesMap K (c.prev i) i ≫ cyclesMap φ i =
      m ≫ boundaryCyclesMap L (c.prev i) i := by
    change boundaryCyclesMap K (c.prev i) i ≫ cyclesMap φ i =
      (Abelian.im (C := C)).map
        ((cyclesImageArrowFunctor (C := C) (c := c) (c.prev i) i).map φ) ≫
          boundaryCyclesMap L (c.prev i) i
    exact (boundaryCyclesMap_naturality φ (c.prev i) i).symm
  change kernel.map (K.homologyπ i) (L.homologyπ i) (cyclesMap φ i) (homologyMap φ i)
      (homologyπ_naturality φ i) ≫ (L.boundaryKernelIso i).hom =
    (K.boundaryKernelIso i).hom ≫ m
  apply (cancel_mono (boundaryCyclesMap L (c.prev i) i)).1
  calc
    _ = kernel.map (K.homologyπ i) (L.homologyπ i) (cyclesMap φ i) (homologyMap φ i)
        (homologyπ_naturality φ i) ≫ kernel.ι (L.homologyπ i) := by
      rw [Category.assoc, L.boundaryKernelIso_hom_boundaryCyclesMap]
    _ = kernel.ι (K.homologyπ i) ≫ cyclesMap φ i := by
      change kernel.lift (L.homologyπ i) (kernel.ι (K.homologyπ i) ≫ cyclesMap φ i) _ ≫
        kernel.ι (L.homologyπ i) = _
      exact kernel.lift_ι _ _ _
    _ = ((K.boundaryKernelIso i).hom ≫ boundaryCyclesMap K (c.prev i) i) ≫
        cyclesMap φ i := by rw [K.boundaryKernelIso_hom_boundaryCyclesMap]
    _ = (K.boundaryKernelIso i).hom ≫ (m ≫ boundaryCyclesMap L (c.prev i) i) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun f : Abelian.image (K.d (c.prev i) i) ⟶ L.cycles i =>
          (K.boundaryKernelIso i).hom ≫ f) hrow)
    _ = _ := (Category.assoc _ _ _).symm

private theorem projective_image_of_zero {X Y : C} (f : X ⟶ Y) (hf : f = 0) :
    Projective (Abelian.image f) := by
  have hp : Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).1
    rw [Abelian.image.fac, hf, Limits.zero_comp]
  have hid : 𝟙 (Abelian.image f) = 0 := by
    apply (cancel_epi (Abelian.factorThruImage f)).1
    rw [Category.comp_id, Limits.comp_zero, hp]
  exact ((IsZero.iff_id_eq_zero _).2 hid).projective

/-- Boundary projectivity covers every differential, including the zero non-edge maps. -/
theorem projective_image_d_of_boundaryKernels
    (hB : ∀ i, Projective (kernel (K.homologyπ i))) (i j : ι) :
    Projective (Abelian.image (K.d i j)) := by
  by_cases hij : c.Rel i j
  · have hi : c.prev j = i := c.prev_eq' hij
    subst i
    exact K.projective_incomingImage_of_boundaryKernel j (hB j)
  · exact projective_image_of_zero (K.d i j) (K.shape i j hij)

/-- Projective boundary and homology objects earn the original complex's splitting. -/
def splittingOfProjectiveBoundaryHomology
    (hB : ∀ i, Projective (kernel (K.homologyπ i)))
    (hH : ∀ i, Projective (K.homology i)) : Splitting K :=
  Splitting.ofProjectiveImagesAndHomology K
    (fun i => K.projective_image_d_of_boundaryKernels hB i (c.next i)) hH

/-- The two original projectivity hypotheses imply splitness
without an ambient supply of projectives. -/
theorem isSplit_of_projectiveBoundaryHomology
    (hB : ∀ i, Projective (kernel (K.homologyπ i)))
    (hH : ∀ i, Projective (K.homology i)) : IsSplit K :=
  ⟨K.splittingOfProjectiveBoundaryHomology hB hH⟩

end HomologicalComplex
