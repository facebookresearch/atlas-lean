/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Kernel correction for descent through a test-object presentation

A lift on the middle object of an actual short-exact presentation restricts to a
kernel-valued map on its first object. Correcting this restriction by a kernel-valued
middle-object map is equivalent to a lift on the quotient object. The proof descends
through the native cokernel of the presentation, preserving its original maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  (S : ShortComplex D) {U V : D} (B : U ⟶ V)

/-- The restriction of an actual presentation-stage lift lands in the kernel of the target map. -/
def presentationKernelRestriction (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U)
    (hz : z ≫ B = S.g ≫ y) : S.X₁ ⟶ kernel B :=
  kernel.lift B (S.f ≫ z) (by
    rw [Category.assoc, hz, ← Category.assoc, S.zero, zero_comp])

/-- The kernel restriction retains the original presentation inclusion and lift. -/
@[reassoc]
theorem presentationKernelRestriction_ι (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U)
    (hz : z ≫ B = S.g ≫ y) :
    S.presentationKernelRestriction B y z hz ≫ kernel.ι B = S.f ≫ z :=
  kernel.lift_ι _ _ _

/-- Actual quotient-object liftability is equivalent to a kernel correction on the presentation. -/
theorem presentation_lift_iff_kernel_correction (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    (∃ q : S.X₃ ⟶ U, q ≫ B = y) ↔
      ∃ k : S.X₂ ⟶ kernel B, S.f ≫ k = S.presentationKernelRestriction B y z hz := by
  letI : Epi S.g := hS.epi_g
  constructor
  · rintro ⟨q, hq⟩
    let k := kernel.lift B (z - S.g ≫ q) (by
      rw [Preadditive.sub_comp, Category.assoc, hq, hz, sub_self])
    refine ⟨k, ?_⟩
    apply (cancel_mono (kernel.ι B)).1
    rw [Category.assoc, kernel.lift_ι, S.presentationKernelRestriction_ι,
      Preadditive.comp_sub, ← Category.assoc, S.zero, zero_comp, sub_zero]
  · rintro ⟨k, hk⟩
    let w := z - k ≫ kernel.ι B
    have hw : S.f ≫ w = 0 := by
      dsimp only [w]
      rw [Preadditive.comp_sub, ← Category.assoc, hk,
        S.presentationKernelRestriction_ι, sub_self]
    let t := CokernelCofork.ofπ w hw
    let q := hS.exact.gIsCokernel.desc t
    have hq : S.g ≫ q = w := hS.exact.gIsCokernel.fac t WalkingParallelPair.one
    refine ⟨q, ?_⟩
    apply (cancel_epi S.g).1
    rw [← Category.assoc, hq]
    dsimp only [w]
    rw [Preadditive.sub_comp, Category.assoc, kernel.condition, comp_zero, sub_zero, hz]

/-- Differences of actual presentation-stage lifts give the kernel correction between
restrictions. -/
def presentationLiftDifference (y : S.X₃ ⟶ V) (z z' : S.X₂ ⟶ U)
    (hz : z ≫ B = S.g ≫ y) (hz' : z' ≫ B = S.g ≫ y) : S.X₂ ⟶ kernel B :=
  kernel.lift B (z - z') (by rw [Preadditive.sub_comp, hz, hz', sub_self])

/-- Restriction differences are exactly the presentation image of the actual lift difference. -/
theorem presentationKernelRestriction_difference (y : S.X₃ ⟶ V)
    (z z' : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) (hz' : z' ≫ B = S.g ≫ y) :
    S.presentationKernelRestriction B y z hz - S.presentationKernelRestriction B y z' hz' =
      S.f ≫ S.presentationLiftDifference B y z z' hz hz' := by
  apply (cancel_mono (kernel.ι B)).1
  rw [Preadditive.sub_comp, S.presentationKernelRestriction_ι,
    S.presentationKernelRestriction_ι, Category.assoc, kernel.lift_ι]
  exact (Preadditive.comp_sub S.f z z').symm

/-- Native projectivity earns a presentation-stage lift from a zero original cokernel
obstruction. -/
def projectivePresentationStageLift [Projective S.X₂]
    (y : S.X₃ ⟶ V) (hy : y ≫ cokernel.π B = 0) : S.X₂ ⟶ U := by
  let l := kernel.lift (cokernel.π B) B (cokernel.condition B)
  let r := kernel.lift (cokernel.π B) (S.g ≫ y) (by rw [Category.assoc, hy, comp_zero])
  letI : Epi l := (cokernelSequence_exact B).epi_kernelLift
  exact Projective.factorThru r l

/-- The chosen projective stage lift has the original target-map composite. -/
@[reassoc]
theorem projectivePresentationStageLift_comp [Projective S.X₂]
    (y : S.X₃ ⟶ V) (hy : y ≫ cokernel.π B = 0) :
    S.projectivePresentationStageLift B y hy ≫ B = S.g ≫ y := by
  let l := kernel.lift (cokernel.π B) B (cokernel.condition B)
  let r := kernel.lift (cokernel.π B) (S.g ≫ y) (by
    rw [Category.assoc, hy, comp_zero])
  letI : Epi l := (cokernelSequence_exact B).epi_kernelLift
  change Projective.factorThru r l ≫ B = S.g ≫ y
  calc
    Projective.factorThru r l ≫ B =
        Projective.factorThru r l ≫ (l ≫ kernel.ι (cokernel.π B)) := by
      dsimp only [l]
      rw [kernel.lift_ι]
    _ = r ≫ kernel.ι (cokernel.π B) := by
      rw [← Category.assoc, Projective.factorThru_comp]
    _ = S.g ≫ y := kernel.lift_ι _ _ _

end CategoryTheory.ShortComplex
