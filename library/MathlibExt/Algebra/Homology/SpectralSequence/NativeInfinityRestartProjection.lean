/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestart

/-! # The original cycle map of actual finite-start invariance at native infinity -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ)

local notation "R" => E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
local notation "Z" => nativeCycles E pq N
local notation "P" => Subobject.pullback Z.arrow
local notation "p" => nativeFinitePageProjection E pq N
local notation "e₀" => nativeRestartPageXIso E pq N 0

/-- The actual infinity-cycle restart map uses the original fixed epic page
projection and the original arithmetic initial-page chart. -/
def nativeRestartInfinityCyclesMap :
    (nativeInfinityCycles E pq : C) ⟶ (nativeInfinityCycles R pq : C) :=
  (Subobject.pullbackContainedIso Z (nativeInfinityCycles E pq)
      (iInf_le (nativeCycles E pq) N)).inv ≫
    (Subobject.imageFactorisation p (P.obj (nativeInfinityCycles E pq))).F.e ≫
      (nativeRestartInfinityCyclesImageIso E pq N).hom ≫
        inv ((Subobject.imageFactorisation e₀.hom (nativeInfinityCycles R pq)).F.e)

/-- The actual native restart is epic on genuine infinity cycles. -/
instance nativeRestartInfinityCyclesMap_epi : Epi (nativeRestartInfinityCyclesMap E pq N) := by
  letI := Subobject.imageFactorisation_projection_epi p (P.obj (nativeInfinityCycles E pq))
  dsimp [nativeRestartInfinityCyclesMap]
  infer_instance

/-- The actual infinity quotient isomorphism has exactly the original native
restart cycle map as its projection characteristic. -/
@[reassoc (attr := simp)]
theorem nativeInfinityRestrictStartIso_projection :
    nativeInfinityPageProjection E pq ≫ (nativeInfinityRestrictStartIso E pq N).hom =
      nativeRestartInfinityCyclesMap E pq N ≫ nativeInfinityPageProjection R pq := by
  unfold nativeInfinityRestrictStartIso nativeRestartInfinityCyclesMap
  simp only [Iso.trans_hom, Iso.symm_hom, nativeInfinityPageProjection,
    nativeInfinityBoundaryInclusion, Category.assoc,
    Subobject.subobjectQuotientPullbackIso_inv_projection_assoc,
    Subobject.subobjectQuotientImageIso_projection_assoc, cokernel.mapIso_hom,
    cokernel.map, cokernel.π_desc_assoc,
    Subobject.subobjectQuotientImageIso_inv_projection_assoc]

/-- The original infinity-cycle restart map lands at the actual finite-page
projection through the original restarted initial-page arithmetic chart. -/
@[reassoc]
theorem nativeRestartInfinityCyclesMap_finiteProjection :
    nativeRestartInfinityCyclesMap E pq N ≫ (nativeInfinityCycles R pq).arrow ≫ e₀.hom =
      nativeInfinityCyclesToStage E pq N ≫ nativeFinitePageProjection E pq N := by
  unfold nativeRestartInfinityCyclesMap
  have hInv :
      inv ((Subobject.imageFactorisation e₀.hom (nativeInfinityCycles R pq)).F.e) ≫
          (nativeInfinityCycles R pq).arrow ≫ e₀.hom =
        ((Subobject.«exists» e₀.hom).obj (nativeInfinityCycles R pq)).arrow := by
    rw [← Subobject.imageFactorisation_projection_arrow]
    simp only [IsIso.inv_hom_id_assoc]
  simp only [Category.assoc, hInv, nativeRestartInfinityCyclesImageIso_arrow,
    Subobject.imageFactorisation_projection_arrow]
  have hSub :
      (Subobject.pullbackContainedIso Z (nativeInfinityCycles E pq)
          (iInf_le (nativeCycles E pq) N)).inv ≫
        (P.obj (nativeInfinityCycles E pq)).arrow = nativeInfinityCyclesToStage E pq N := by
    apply (cancel_mono Z.arrow).1
    rw [Category.assoc, ← Subobject.pullbackContainedIso_arrow]
    simp only [Iso.inv_hom_id_assoc, nativeInfinityCyclesToStage, Subobject.ofLE_arrow]
  rw [← Category.assoc, hSub]

end CategoryTheory.SpectralSequence
