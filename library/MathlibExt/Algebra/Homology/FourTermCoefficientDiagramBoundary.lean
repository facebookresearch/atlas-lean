/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryTransport
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels

/-!
# Boundary comparison for diagrams of additive coefficient functors

An arbitrary diagram of additive functors uncarries to one additive functor into the
functor category. The boundary of its mapped original row evaluates to each coefficient
boundary through the native kernel and cokernel charts. This is an isomorphism of arrows;
it does not require the boundary map itself to be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vJ uJ vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ComposableArrows C 3} (hS : S.Exact)
  (H : J ⥤ (C ⥤ D)) [∀ j : J, (H.obj j).Additive]

/-- Uncurrying retains the actual additive coefficient law at every diagram object. -/
instance coefficientFlip_additive : H.flip.Additive where
  map_add f g := by
    ext j
    exact (H.obj j).map_add f g

/-- The global coefficient boundary is read pointwise through the native quotient and
kernel charts. -/
theorem coefficientBoundary_pointwise (j : J) :
    (hS.fourTermBoundaryTransport H.flip).app j ≫
        (PreservesKernel.iso ((evaluation J D).obj j) (H.flip.map (S.map' 2 3))).hom =
      (PreservesCokernel.iso ((evaluation J D).obj j) (H.flip.map (S.map' 0 1))).hom ≫
        hS.fourTermBoundaryTransport (H.obj j) := by
  have h := hS.fourTermBoundaryTransport_comp_functors H.flip ((evaluation J D).obj j)
  change hS.fourTermBoundaryTransport (H.obj j) =
    cokernelComparison (H.flip.map (S.map' 0 1)) ((evaluation J D).obj j) ≫
      (hS.fourTermBoundaryTransport H.flip).app j ≫
        kernelComparison (H.flip.map (S.map' 2 3)) ((evaluation J D).obj j) at h
  have hc := congrArg (fun f =>
    (PreservesCokernel.iso ((evaluation J D).obj j) (H.flip.map (S.map' 0 1))).hom ≫ f) h
  rw [← PreservesCokernel.iso_inv, Category.assoc, Iso.hom_inv_id_assoc] at hc
  rw [PreservesKernel.iso_hom]
  exact hc.symm

/-- Each evaluated global boundary is the actual coefficient boundary as an arrow. -/
def coefficientBoundaryArrowIso (j : J) :
    Arrow.mk ((hS.fourTermBoundaryTransport H.flip).app j) ≅
      Arrow.mk (hS.fourTermBoundaryTransport (H.obj j)) :=
  Arrow.isoMk
    (PreservesCokernel.iso ((evaluation J D).obj j) (H.flip.map (S.map' 0 1)))
    (PreservesKernel.iso ((evaluation J D).obj j) (H.flip.map (S.map' 2 3)))
    (hS.coefficientBoundary_pointwise H j).symm

/-- The original representative characteristic is retained at each coefficient diagram object. -/
@[reassoc]
theorem coefficientBoundary_pointwise_π_ι (j : J) :
    cokernel.π ((H.obj j).map (S.map' 0 1)) ≫
        hS.fourTermBoundaryTransport (H.obj j) ≫
          kernel.ι ((H.obj j).map (S.map' 2 3)) = (H.obj j).map (S.map' 1 2) :=
  hS.fourTermBoundaryTransport_π_ι (H.obj j)

section PreservedOriginalCharts

variable [∀ j : J, PreservesColimit (parallelPair (S.map' 0 1) 0) (H.obj j)]
  [∀ j : J, PreservesLimit (parallelPair (S.map' 2 3) 0) (H.obj j)]

/-- Preserving the two designated original charts makes each actual coefficient boundary
invertible. -/
theorem coefficientBoundary_pointwise_isIso (j : J) :
    IsIso ((hS.fourTermBoundaryTransport H.flip).app j) := by
  letI : IsIso (hS.fourTermBoundaryTransport (H.obj j)) := by
    dsimp only [fourTermBoundaryTransport]
    infer_instance
  let e₁ := PreservesCokernel.iso ((evaluation J D).obj j) (H.flip.map (S.map' 0 1))
  let e₂ := PreservesKernel.iso ((evaluation J D).obj j) (H.flip.map (S.map' 2 3))
  have he : (hS.fourTermBoundaryTransport H.flip).app j =
      e₁.hom ≫ hS.fourTermBoundaryTransport (H.obj j) ≫ e₂.inv := by
    apply (cancel_mono e₂.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hS.coefficientBoundary_pointwise H j
  rw [he]
  infer_instance

/-- The coefficient-family boundary is invertible by its constructed pointwise charts. -/
theorem coefficientBoundary_global_isIso : IsIso (hS.fourTermBoundaryTransport H.flip) :=
  (NatTrans.isIso_iff_isIso_app _).2 (hS.coefficientBoundary_pointwise_isIso H)

end PreservedOriginalCharts

end CategoryTheory.ComposableArrows.Exact
