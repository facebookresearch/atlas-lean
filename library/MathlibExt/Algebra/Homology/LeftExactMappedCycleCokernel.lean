/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Mapped cycles under a left-exact coefficient functor

A left-exact additive functor preserves the kernel defining cycles, even when
it does not preserve homology. The kernel comparison identifies mapped cycles
with the image of the cycles. Its differential characteristic gives
a cokernel comparison for cohomology of the termwise mapped complex.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The cycles of the termwise mapped complex identify with the mapped kernel
of the differential, using preservation of kernels only. -/
def leftExactMapCyclesIso (I : CochainComplex C ℤ) (i : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).cycles i ≅
      F.obj (I.cycles i) :=
  (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).cyclesIsKernel
    i (i+1) (by simp)).conePointUniqueUpToIso
      (KernelFork.mapIsLimit _ (I.cyclesIsKernel i (i+1) (by simp)) F)

/-- The comparison retains the cycle inclusion as its characteristic
map, so no full homology-preservation premise is needed. -/
@[reassoc]
theorem leftExactMapCyclesIso_hom_iCycles (I : CochainComplex C ℤ) (i : ℤ) :
    (F.leftExactMapCyclesIso I i).hom ≫ F.map (I.iCycles i) =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).iCycles i := by
  dsimp only [leftExactMapCyclesIso]
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).cyclesIsKernel
      i (i+1) (by simp))
    (KernelFork.mapIsLimit _ (I.cyclesIsKernel i (i+1) (by simp)) F)
    WalkingParallelPair.zero

/-- The comparison reads the differential's cycle lift through the original
coefficient map, preserving its exact value. -/
@[reassoc]
theorem leftExactMapCyclesIso_toCycles (I : CochainComplex C ℤ) (i : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).toCycles (i-1) i ≫
      (F.leftExactMapCyclesIso I i).hom = F.map (I.toCycles (i-1) i) := by
  let hk := KernelFork.mapIsLimit _ (I.cyclesIsKernel i (i+1) (by simp)) F
  letI : Mono (F.map (I.iCycles i)) := mono_of_isLimit_fork hk
  apply (cancel_mono (F.map (I.iCycles i))).1
  rw [Category.assoc, F.leftExactMapCyclesIso_hom_iCycles,
    HomologicalComplex.toCycles_i, ← F.map_comp, I.toCycles_i] <;> rfl

/-- Cohomology of the termwise mapped complex is computed by the cokernel of
the differential's cycle lift after coefficient mapping. -/
def leftExactMappedHomologyCokernelIso (I : CochainComplex C ℤ) (i : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology i ≅
      cokernel (F.map (I.toCycles (i-1) i)) := by
  let M := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let q : M.homology i ≅ cokernel (M.toCycles (i-1) i) :=
    (M.homologyIsCokernel (i-1) i (by simp)).coconePointUniqueUpToIso
      (cokernelIsCokernel (M.toCycles (i-1) i))
  exact q ≪≫ cokernel.mapIso (M.toCycles (i-1) i) (F.map (I.toCycles (i-1) i))
    (Iso.refl _) (F.leftExactMapCyclesIso I i) (by
      simpa only [Category.id_comp] using F.leftExactMapCyclesIso_toCycles I i)

end CategoryTheory.Functor
