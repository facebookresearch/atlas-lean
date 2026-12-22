/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompCoefficients
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompCoefficients
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The exact coefficient sign condition for the native connecting map

Only the specified kernel of `g` and cokernel of `f` are needed to compare the
kernel-to-cokernel obstruction. The native connecting map is its negative.
Its coefficient square commutes precisely when the coefficient functor preserves
negation of that actual obstruction morphism. Additivity, or a zero original
obstruction, supplies this intrinsic condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory

open Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
  [PreservesLimit (parallelPair g 0) F]
  [PreservesColimit (parallelPair f 0) F]

/-- The original obstruction has its actual kernel/cokernel coefficient readout. -/
lemma kernelCokernelCompObstruction_coefficients :
    (PreservesKernel.iso F g).hom ≫ kernelCokernelCompObstruction (F.map f) (F.map g) ≫
        (PreservesCokernel.iso F f).inv =
      F.map (kernelCokernelCompObstruction f g) := by
  calc
    _ = ((PreservesKernel.iso F g).hom ≫ kernel.ι (F.map g)) ≫
        (cokernel.π (F.map f) ≫ (PreservesCokernel.iso F f).inv) := by
      simp only [kernelCokernelCompObstruction, Category.assoc]
    _ = F.map (kernel.ι g) ≫ F.map (cokernel.π f) := by
      rw [kernelCompCoefficientKernelIso_hom_ι, cokernelCompCoefficientIso_π_inv]
    _ = F.map (kernel.ι g ≫ cokernel.π f) := (F.map_comp _ _).symm
    _ = _ := rfl

/-- The native image connecting map reads the negative of the original mapped obstruction. -/
lemma kernelCokernelCompSequence_delta_coefficients_read :
    (PreservesKernel.iso F g).hom ≫ kernelCokernelCompSequence.δ (F.map f) (F.map g) ≫
        (PreservesCokernel.iso F f).inv =
      -F.map (kernelCokernelCompObstruction f g) := by
  calc
    _ = -((PreservesKernel.iso F g).hom ≫
        kernelCokernelCompObstruction (F.map f) (F.map g) ≫
        (PreservesCokernel.iso F f).inv) := by
      simp only [kernelCokernelCompSequence_delta, Preadditive.neg_comp, Preadditive.comp_neg]
    _ = _ := congrArg (fun a => -a) (kernelCokernelCompObstruction_coefficients F f g)

/-- The native coefficient square is governed exactly by negation of the actual obstruction. -/
theorem kernelCokernelCompSequence_delta_coefficients_iff :
    (PreservesKernel.iso F g).hom ≫ kernelCokernelCompSequence.δ (F.map f) (F.map g) =
        F.map (kernelCokernelCompSequence.δ f g) ≫ (PreservesCokernel.iso F f).hom ↔
      F.map (-kernelCokernelCompObstruction f g) =
        -F.map (kernelCokernelCompObstruction f g) := by
  rw [← cancel_mono (PreservesCokernel.iso F f).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [kernelCokernelCompSequence_delta_coefficients_read, kernelCokernelCompSequence_delta]
  exact eq_comm

/-- Preservation of negation on the specified obstruction gives the actual native coefficient square. -/
theorem kernelCokernelCompSequence_delta_coefficients
    (hneg : F.map (-kernelCokernelCompObstruction f g) =
      -F.map (kernelCokernelCompObstruction f g)) :
    (PreservesKernel.iso F g).hom ≫ kernelCokernelCompSequence.δ (F.map f) (F.map g) =
      F.map (kernelCokernelCompSequence.δ f g) ≫ (PreservesCokernel.iso F f).hom :=
  (kernelCokernelCompSequence_delta_coefficients_iff F f g).mpr hneg

/-- An additive coefficient functor supplies the intrinsic sign condition. -/
theorem kernelCokernelCompSequence_delta_coefficients_of_additive [F.Additive] :
    (PreservesKernel.iso F g).hom ≫ kernelCokernelCompSequence.δ (F.map f) (F.map g) =
      F.map (kernelCokernelCompSequence.δ f g) ≫ (PreservesCokernel.iso F f).hom :=
  kernelCokernelCompSequence_delta_coefficients F f g (by simp only [Functor.map_neg])

/-- A zero original obstruction supplies the sign condition using only zero preservation. -/
theorem kernelCokernelCompSequence_delta_coefficients_of_obstruction_zero
    (h : kernelCokernelCompObstruction f g = 0) :
    (PreservesKernel.iso F g).hom ≫ kernelCokernelCompSequence.δ (F.map f) (F.map g) =
      F.map (kernelCokernelCompSequence.δ f g) ≫ (PreservesCokernel.iso F f).hom :=
  kernelCokernelCompSequence_delta_coefficients F f g (by rw [h, neg_zero, F.map_zero, neg_zero])

end CategoryTheory
