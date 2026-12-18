/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeRestartFiniteImages
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityCofinalTail
public import MathlibExt.CategoryTheory.Abelian.MonoSubobjectPullbackSup

/-! # Genuine infinity subobjects under the actual native finite-page restart -/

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

/-- The kernel of an actual isomorphism is the zero subobject. -/
theorem nativeKernelSubobject_eq_bot_of_isIso {X Y : C} (e : X ⟶ Y) [IsIso e] :
    kernelSubobject e = ⊥ := by
  change Subobject.mk (kernel.ι e) = ⊥
  apply Subobject.mk_eq_bot_iff_zero.2
  apply (cancel_mono e).1
  rw [kernel.condition, zero_comp]

/-- A fixed actual isomorphism carries arbitrary subobject intersections to
their image intersections. -/
theorem nativeExists_iInf_of_isIso {X Y : C} (e : X ⟶ Y) [IsIso e]
    (A : ℕ → Subobject X) :
    (Subobject.«exists» e).obj (⨅ k, A k) = ⨅ k, (Subobject.«exists» e).obj (A k) :=
  Subobject.exists_iInf_of_kernel_le e A
    (fun k => by rw [nativeKernelSubobject_eq_bot_of_isIso]; exact bot_le)

variable (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ)

local notation "R" => E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
local notation "Z" => nativeCycles E pq N
local notation "P" => Subobject.pullback Z.arrow
local notation "p" => nativeFinitePageProjection E pq N
local notation "e₀" => nativeRestartPageXIso E pq N 0

/-- The original later cycle intersections are the pullback of the genuine
original infinity cycles to the same native stage-`N` cycle object. -/
theorem nativeRestartCycleInputs_iInf :
    (⨅ k, nativeRestartCycleInput E pq N k) = P.obj (nativeInfinityCycles E pq) := by
  unfold nativeRestartCycleInput
  rw [← Subobject.pullback_iInf]
  exact congrArg P.obj (nativeInfinityTailCycles_eq E pq N)

/-- The original later boundary unions are the pullback of the genuine
original infinity boundaries to that same native stage-`N` cycle object. -/
theorem nativeRestartBoundaryInputs_iSup :
    (⨆ k, nativeRestartBoundaryInput E pq N k) = P.obj (nativeInfinityBoundaries E pq) := by
  unfold nativeRestartBoundaryInput
  rw [← Subobject.pullback_iSup_of_le Z (fun k => nativeBoundaries E pq (N + k))
    (fun k => nativeBoundaries_le_cycles_all E pq (N + k) N)]
  exact congrArg P.obj (nativeInfinityTailBoundaries_eq E pq N)

/-- The actual finite restart carries genuine infinity cycles to the image of
the original infinity cycles through the same fixed epic native page projection. -/
theorem nativeRestartInfinityCycles_eq_image :
    (Subobject.«exists» e₀.hom).obj (nativeInfinityCycles R pq) =
      (Subobject.«exists» p).obj (P.obj (nativeInfinityCycles E pq)) := by
  calc
    _ = ⨅ k, (Subobject.«exists» e₀.hom).obj (nativeCycles R pq k) :=
      nativeExists_iInf_of_isIso _ _
    _ = ⨅ k, (Subobject.«exists» p).obj (nativeRestartCycleInput E pq N k) :=
      iInf_congr (fun k => nativeRestartCycles_eq_image E pq N k)
    _ = (Subobject.«exists» p).obj (⨅ k, nativeRestartCycleInput E pq N k) :=
      (Subobject.exists_iInf_of_kernel_le p _
        (nativeRestartCycleInput_contains_kernel E pq N)).symm
    _ = _ := by rw [nativeRestartCycleInputs_iInf]

/-- The actual finite restart carries genuine infinity boundaries to the image
of the original boundary union through that same original epic projection. -/
theorem nativeRestartInfinityBoundaries_eq_image :
    (Subobject.«exists» e₀.hom).obj (nativeInfinityBoundaries R pq) =
      (Subobject.«exists» p).obj (P.obj (nativeInfinityBoundaries E pq)) := by
  calc
    _ = ⨆ k, (Subobject.«exists» e₀.hom).obj (nativeBoundaries R pq k) :=
      Subobject.exists_iSup _ _
    _ = ⨆ k, (Subobject.«exists» p).obj (nativeRestartBoundaryInput E pq N k) :=
      iSup_congr (fun k => nativeRestartBoundaries_eq_image E pq N k)
    _ = (Subobject.«exists» p).obj (⨆ k, nativeRestartBoundaryInput E pq N k) :=
      (Subobject.exists_iSup _ _).symm
    _ = _ := by rw [nativeRestartBoundaryInputs_iSup]

/-- The original fixed page-projection kernel lies in the pulled-back genuine
boundary union, because it is the actual finite boundary input at offset zero. -/
theorem nativeRestartInfinityBoundaryInput_contains_kernel :
    kernelSubobject p ≤ P.obj (nativeInfinityBoundaries E pq) := by
  rw [← nativeRestartBoundaryInput_zero_eq_kernel E pq N]
  change P.obj (nativeBoundaries E pq N) ≤ P.obj (nativeInfinityBoundaries E pq)
  exact (Subobject.existsPullbackAdj Z.arrow).gc.monotone_u
    (le_iSup (nativeBoundaries E pq) N)

end CategoryTheory.SpectralSequence
