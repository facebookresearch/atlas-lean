/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CofinalCoefficientBoundaryTransport
public import MathlibExt.CategoryTheory.Limits.ArrowIsoLiftFibers

/-!
# Whole lift fibers and mapped homology errors under cofinal coefficient transport

The actual cofinal coefficient chart identifies both boundary arrows, their complete
categorical lift fibers, and both mapped interior homology errors. The cokernel projection
characteristic gives invariance of the explicit second-homology obstruction, without a
projectivity or aggregate-exactness premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vK uK vJ uJ vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasColimitsOfShape K D] [HasColimitsOfShape J D]
  (H : J ⥤ (C ⥤ D)) [∀ j : J, (H.obj j).Additive] (R : K ⥤ J) [R.Final]
  {S : ComposableArrows C 3} (hS : S.Exact) (P : D)

local notation "A" => (R ⋙ H).flip ⋙ colim (J := K) (C := D)
local notation "B" => H.flip ⋙ colim (J := J) (C := D)
local notation "a" => hS.fourTermBoundaryTransport A
local notation "b" => hS.fourTermBoundaryTransport B
local notation "e" => hS.cofinalCoefficientBoundaryArrowIso H R
local notation "l" => (Arrow.leftFunc : Arrow D ⥤ D).mapIso e
local notation "r" => (Arrow.rightFunc : Arrow D ⥤ D).mapIso e

/-- Cofinal transport identifies the complete lift fiber through the original component maps. -/
def cofinalBoundaryLiftFiberEquiv (y : P ⟶ kernel (A.map (S.map' 2 3))) :
    { z : P ⟶ cokernel (A.map (S.map' 0 1)) // z ≫ a = y } ≃
      { z : P ⟶ cokernel (B.map (S.map' 0 1)) // z ≫ b = y ≫ r.hom } :=
  arrowIsoLiftFiberEquiv e P y

/-- Existence of an actual categorical lift is invariant under cofinal coefficient transport. -/
theorem cofinalBoundary_exists_lift_iff (y : P ⟶ kernel (A.map (S.map' 2 3))) :
    (∃ z : P ⟶ cokernel (A.map (S.map' 0 1)), z ≫ a = y) ↔
      ∃ z : P ⟶ cokernel (B.map (S.map' 0 1)), z ≫ b = y ≫ r.hom := by
  constructor
  · rintro ⟨z, hz⟩
    let w := hS.cofinalBoundaryLiftFiberEquiv H R P y ⟨z, hz⟩
    exact ⟨w.val, w.property⟩
  · rintro ⟨z, hz⟩
    let w := (hS.cofinalBoundaryLiftFiberEquiv H R P y).symm ⟨z, hz⟩
    exact ⟨w.val, w.property⟩

/-- The first mapped homology errors are identified by the actual cofinal kernel square. -/
def cofinalFirstMappedHomologyIso :
    ((hS.sc' 0 1 2).map A).homology ≅ ((hS.sc' 0 1 2).map B).homology :=
  hS.firstMappedHomologyKernelIso A ≪≫ kernel.mapIso a b l r e.hom.w.symm ≪≫
    (hS.firstMappedHomologyKernelIso B).symm

/-- The second mapped homology errors are identified by the actual cofinal cokernel square. -/
def cofinalSecondMappedHomologyIso :
    ((hS.sc' 1 2 3).map A).homology ≅ ((hS.sc' 1 2 3).map B).homology :=
  hS.secondMappedHomologyCokernelIso A ≪≫ cokernel.mapIso a b l r e.hom.w.symm ≪≫
    (hS.secondMappedHomologyCokernelIso B).symm

/-- The cofinal homology-error chart retains the original cokernel projection characteristic. -/
@[reassoc]
theorem cofinalSecondMappedHomologyIso_obstruction :
    cokernel.π a ≫ (hS.secondMappedHomologyCokernelIso A).inv ≫
        (hS.cofinalSecondMappedHomologyIso H R).hom =
      r.hom ≫ cokernel.π b ≫ (hS.secondMappedHomologyCokernelIso B).inv := by
  simp only [cofinalSecondMappedHomologyIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc_assoc]

/-- Vanishing of the original explicit homology obstruction is invariant under the cofinal chart. -/
theorem cofinalBoundary_obstruction_zero_iff (y : P ⟶ kernel (A.map (S.map' 2 3))) :
    y ≫ cokernel.π a ≫ (hS.secondMappedHomologyCokernelIso A).inv = 0 ↔
      y ≫ r.hom ≫ cokernel.π b ≫ (hS.secondMappedHomologyCokernelIso B).inv = 0 := by
  rw [← cancel_mono (hS.cofinalSecondMappedHomologyIso H R).hom]
  simp only [Category.assoc, zero_comp]
  rw [hS.cofinalSecondMappedHomologyIso_obstruction_assoc H R]

end CategoryTheory.ComposableArrows.Exact
