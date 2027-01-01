/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExtTest.KTheory.Waldhausen.K0.BasicTests
import MathlibExt.KTheory.Waldhausen.K0.ArrowIndex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod

/-! # The index of a rational map of rank one

For `(x, y) ↦ (x, 0, 0)` the actual categorical kernel is the second axis and the
actual cokernel is the projection onto the last two coordinates. The landed dimension
lift therefore evaluates the native arrow index to `1 - 2 = -1`.
-/

open CategoryTheory Limits CategoryTheory.Waldhausen WaldhausenKTheory

namespace MathlibExtTest.WaldhausenK0

attribute [local instance] instWaldhausenCategoryWithoutGluingVect
attribute [local instance] arrowHasZeroObject pointwiseArrowWaldhausen

example {X Y : Arrow Vect} (s : X ⟶ Y) :
    IsCofibration s ↔ Mono s.left ∧ Mono s.right :=
  pointwiseArrow_isCofibration_iff s

example {X Y : Arrow Vect} (s : X ⟶ Y) :
    IsWeakEquivalence s ↔ IsIso s.left ∧ IsIso s.right :=
  pointwiseArrow_isWeakEquivalence_iff s

noncomputable section

private abbrev V₁ : Vect := FGModuleCat.of ℚ ℚ
private abbrev V₂ : Vect := FGModuleCat.of ℚ (ℚ × ℚ)
private abbrev V₃ : Vect := FGModuleCat.of ℚ (ℚ × (ℚ × ℚ))

private def rankOne : V₂ ⟶ V₃ :=
  FGModuleCat.ofHom ((LinearMap.inl ℚ ℚ (ℚ × ℚ)).comp (LinearMap.fst ℚ ℚ ℚ))

example (x y : ℚ) : rankOne.hom (x, y) = (x, 0, 0) := rfl

private def kernelAxis : V₁ ⟶ V₂ := FGModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ)
private def tailProjection : V₃ ⟶ V₂ := FGModuleCat.ofHom (LinearMap.snd ℚ ℚ (ℚ × ℚ))

private theorem kernelAxis_comp : kernelAxis ≫ rankOne = 0 := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private theorem rankOne_comp_tail : rankOne ≫ tailProjection = 0 := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private def axisIsKernel : IsLimit (KernelFork.ofι kernelAxis kernelAxis_comp) := by
  refine KernelFork.IsLimit.ofι _ _ (fun g _ =>
    FGModuleCat.ofHom ((LinearMap.snd ℚ ℚ ℚ).comp g.hom.hom)) ?_ ?_
  · intro W g hg
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun k : W ⟶ V₃ => (k.hom (x : W)).1) hg
    change (g.hom x).1 = 0 at hx
    change (0, (g.hom x).2) = g.hom x
    exact Prod.ext hx.symm rfl
  · intro W g _ m hm
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun k : W ⟶ V₂ => (k.hom (x : W)).2) hm

private def tailIsCokernel : IsColimit (CokernelCofork.ofπ tailProjection rankOne_comp_tail) := by
  refine CokernelCofork.IsColimit.ofπ _ _ (fun g _ =>
    FGModuleCat.ofHom (g.hom.hom.comp (LinearMap.inr ℚ ℚ (ℚ × ℚ)))) ?_ ?_
  · intro W g hg
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun k : V₂ ⟶ W => k.hom (x.1, 0)) hg
    change g.hom (x.1, (0, 0)) = 0 at hx
    change g.hom (0, x.2) = g.hom x
    have decomp : ((x.1, (0, 0)) : ℚ × (ℚ × ℚ)) + (0, x.2) = x :=
      Prod.ext (add_zero _) (zero_add _)
    calc
      g.hom (0, x.2) = g.hom (((x.1, (0, 0)) : ℚ × (ℚ × ℚ)) + (0, x.2)) := by
        rw [map_add, hx, zero_add]
      _ = g.hom x := congrArg g.hom decomp
  · intro W g _ m hm
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun k : V₃ ⟶ W => k.hom (0, x)) hm

private theorem dimension_mk (X : Vect) : dimensionLift (K0.mk X) = (Module.finrank ℚ X : ℤ) := by
  rw [dimensionLift, K0.lift_mk]
  rfl

private theorem rankOne_kernel_finrank : Module.finrank ℚ (kernel rankOne : Vect) = 1 := by
  let e := (kernelIsKernel rankOne).conePointUniqueUpToIso axisIsKernel
  exact (FGModuleCat.isoToLinearEquiv e).finrank_eq.trans (by simp)

private theorem rankOne_cokernel_finrank : Module.finrank ℚ (cokernel rankOne : Vect) = 2 := by
  let e := (cokernelIsCokernel rankOne).coconePointUniqueUpToIso tailIsCokernel
  exact (FGModuleCat.isoToLinearEquiv e).finrank_eq.trans (by simp [Module.finrank_prod])

private theorem rankOne_index : dimensionLift (K0.arrowIndex (K0.mk (Arrow.mk rankOne))) = -1 := by
  rw [K0.arrowIndex_mk_eq_kernel_sub_cokernel (fun _ h => h), map_sub,
    dimension_mk, dimension_mk]
  change ((Module.finrank ℚ (kernel rankOne : Vect) : ℕ) : ℤ) -
    ((Module.finrank ℚ (cokernel rankOne : Vect) : ℕ) : ℤ) = -1
  rw [rankOne_kernel_finrank, rankOne_cokernel_finrank]
  decide

end

end MathlibExtTest.WaldhausenK0
