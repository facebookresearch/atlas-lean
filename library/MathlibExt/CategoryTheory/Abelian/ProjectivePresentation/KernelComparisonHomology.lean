/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The native kernel comparison is the zero-incoming homology comparison

The actual short complex `0 → X → Y` has homology canonically isomorphic
to the native kernel of its outgoing morphism. Its homology cokernel is a
zero-map cokernel and is preserved by every additive functor. Transporting
the general homology comparison through these original source and target
charts gives precisely the existing native kernel comparison. No new
kernel-comparison factory or preservation-of-kernels premise is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits
open scoped ZeroObject

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (S : ShortComplex C) (hf : S.f = 0)

/-- Native zero-boundary and cycle-kernel charts identify homology with the actual kernel. -/
def homologyKernelIsoOfZeroF : S.homology ≅ kernel S.g :=
  (S.asIsoHomologyπ hf).symm ≪≫ S.cyclesIsoKernel

/-- The homology-kernel chart retains the native cycle-class projection. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyKernelIsoOfZeroF_hom :
    S.homologyπ ≫ (homologyKernelIsoOfZeroF S hf).hom = S.cyclesIsoKernel.hom := by
  change (S.asIsoHomologyπ hf).hom ≫ (S.asIsoHomologyπ hf).inv ≫
    S.cyclesIsoKernel.hom = S.cyclesIsoKernel.hom
  exact Iso.hom_inv_id_assoc _ _

/-- The native cycle-kernel isomorphism retains the original cycle inclusion. -/
@[reassoc (attr := simp)]
lemma cyclesIsoKernel_hom_inclusion :
    S.cyclesIsoKernel.hom ≫ kernel.ι S.g = S.iCycles :=
  kernel.lift_ι _ _ _

/-- The inverse native cycle-kernel chart gives the original native kernel inclusion. -/
@[reassoc (attr := simp)]
lemma cyclesIsoKernel_inv_inclusion :
    S.cyclesIsoKernel.inv ≫ S.iCycles = kernel.ι S.g :=
  S.liftCycles_i _ _

/-- The homology chart has exactly the original cycle and kernel inclusion characteristic. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyKernelIsoOfZeroF_hom_inclusion :
    S.homologyπ ≫ (homologyKernelIsoOfZeroF S hf).hom ≫ kernel.ι S.g = S.iCycles := by
  rw [← Category.assoc, homologyπ_homologyKernelIsoOfZeroF_hom,
    cyclesIsoKernel_hom_inclusion]

/-- The inverse homology-kernel chart uses the original native cycle projection. -/
lemma homologyKernelIsoOfZeroF_inv :
    (homologyKernelIsoOfZeroF S hf).inv = S.cyclesIsoKernel.inv ≫ S.homologyπ := rfl

variable {X Y : C} (f : X ⟶ Y)

/-- The actual zero-incoming short complex retains the original outgoing morphism. -/
def zeroIncomingComplex : ShortComplex C :=
  ShortComplex.mk (0 : (0 : C) ⟶ X) f (by simp)

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- Its actual zero-boundary homology cokernel is preserved by every additive functor. -/
instance zeroIncoming_preservesHomologyCokernel :
    PreservesColimit (parallelPair (zeroIncomingComplex f).toCycles 0) F :=
  preservesCokernel_zero' F _ ((isZero_zero C).eq_of_src _ _)

/-- The actual mapped incoming differential remains zero. -/
lemma zeroIncoming_map_f_zero : ((zeroIncomingComplex f).map F).f = 0 := by
  change F.map (0 : (0 : C) ⟶ X) = 0
  exact F.map_zero

/-- The mapped zero-incoming complex has the original native mapped-kernel chart. -/
def zeroIncomingMappedHomologyKernelIso :
    ((zeroIncomingComplex f).map F).homology ≅ kernel (F.map f) :=
  homologyKernelIsoOfZeroF ((zeroIncomingComplex f).map F) (zeroIncoming_map_f_zero f F)

/-- Transporting general homology comparison through actual kernel charts gives the native map. -/
lemma kernelComparison_eq_transported_homologyCokernelComparison :
    F.map (homologyKernelIsoOfZeroF (zeroIncomingComplex f) rfl).inv ≫
        homologyCokernelComparison (zeroIncomingComplex f) F ≫
          (zeroIncomingMappedHomologyKernelIso f F).hom = kernelComparison f F := by
  let S := zeroIncomingComplex f
  apply (cancel_mono (kernel.ι (F.map f))).mp
  rw [homologyKernelIsoOfZeroF_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (F.map S.homologyπ) (homologyCokernelComparison S F)
      ((zeroIncomingMappedHomologyKernelIso f F).hom ≫ kernel.ι (F.map f)),
    map_homologyπ_homologyCokernelComparison, Category.assoc,
    homologyπ_homologyKernelIsoOfZeroF_hom_inclusion,
    homologyCyclesComparison_i, ← Functor.map_comp,
    cyclesIsoKernel_inv_inclusion, kernelComparison_comp_ι]
  all_goals rfl

end CategoryTheory.ShortComplex
