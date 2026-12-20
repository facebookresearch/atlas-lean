/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeSourceRefinementExact
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeTargetRefinementExact

/-!
# Universal characteristics of native refinement layers

The relative source layer is the actual kernel of source refinement and
the target-range layer is the actual cokernel of target refinement. Native
exactness supplies their limiting forks. Maps killed by refinement lift
uniquely through the original source-layer inclusion; maps killing target
refinement descend uniquely through the original target-layer projection.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F₀ F₁ : Submodule R M) (G : Submodule R N)
  (hF : F₀ ≤ F₁) (h₁ : F₁ ≤ G.comap f)

/-- The source-layer inclusion is the native limiting kernel fork of actual refinement. -/
def filteredRangeSourceLayerIsKernel :
    IsLimit (KernelFork.ofι
      (f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁)
      (f.filteredRangeSourceLayerInclusion_comp F₀ F₁ G hF h₁)) :=
  let S := f.filteredRangeSourceRefinementNativeRow F₀ F₁ G hF h₁
  let hS := f.filteredRangeSourceRefinementNativeRow_shortExact F₀ F₁ G hF h₁
  letI : Mono S.f := hS.mono_f
  hS.exact.fIsKernel

/-- Every original map killed by source refinement has a unique source-layer lift. -/
theorem filteredRangeSourceLayer_lift_existsUnique {A : ModuleCat.{uM} R}
    (k : A ⟶ f.filteredRangeCokernel F₀ G (hF.trans h₁))
    (hk : k ≫ f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁ = 0) :
    ∃! d : A ⟶ ModuleCat.of R (f.filteredRangeSourceImageLayer F₀ F₁ G hF h₁),
      d ≫ f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁ = k := by
  let K := f.filteredRangeSourceLayerIsKernel F₀ F₁ G hF h₁
  let fork := KernelFork.ofι k hk
  refine ⟨K.lift fork, ?_, ?_⟩
  · simpa using K.fac fork WalkingParallelPair.zero
  · intro d hd
    letI := f.filteredRangeSourceLayerInclusion_mono F₀ F₁ G hF h₁
    apply (cancel_mono (f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁)).1
    rw [hd]
    exact (by simpa using K.fac fork WalkingParallelPair.zero).symm

/-- The native universal source-layer lift retains its original inclusion characteristic. -/
def filteredRangeSourceLayerLift {A : ModuleCat.{uM} R}
    (k : A ⟶ f.filteredRangeCokernel F₀ G (hF.trans h₁))
    (hk : k ≫ f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁ = 0) :
    A ⟶ ModuleCat.of R (f.filteredRangeSourceImageLayer F₀ F₁ G hF h₁) :=
  (f.filteredRangeSourceLayerIsKernel F₀ F₁ G hF h₁).lift (KernelFork.ofι k hk)

/-- The original inclusion determines the actual native universal lift. -/
@[reassoc]
theorem filteredRangeSourceLayerLift_inclusion {A : ModuleCat.{uM} R}
    (k : A ⟶ f.filteredRangeCokernel F₀ G (hF.trans h₁))
    (hk : k ≫ f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁ = 0) :
    f.filteredRangeSourceLayerLift F₀ F₁ G hF h₁ k hk ≫
      f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁ = k := by
  exact (f.filteredRangeSourceLayerIsKernel F₀ F₁ G hF h₁).fac
    (KernelFork.ofι k hk) WalkingParallelPair.zero

section Target

variable (F : Submodule R M) (G₀ G₁ : Submodule R N)
  (hG : G₀ ≤ G₁) (h₀ : F ≤ G₀.comap f)

/-- The actual target-layer projection is the native colimiting cokernel cofork. -/
def filteredRangeTargetLayerIsCokernel :
    IsColimit (CokernelCofork.ofπ
      (f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀)
      (f.filteredRangeTargetChartInclusion_projection F G₀ G₁ hG h₀)) :=
  let S := f.filteredRangeTargetRefinementNativeRow F G₀ G₁ hG h₀
  let hS := f.filteredRangeTargetRefinementNativeRow_shortExact F G₀ G₁ hG h₀
  letI : Epi S.g := hS.epi_g
  hS.exact.gIsCokernel

/-- Every original map killing target refinement descends uniquely to the actual layer. -/
theorem filteredRangeTargetLayer_desc_existsUnique {A : ModuleCat.{uM} R}
    (k : f.filteredRangeCokernel F G₁ (h₀.trans (Submodule.comap_mono hG)) ⟶ A)
    (hk : f.filteredRangeTargetChartInclusion F G₀ G₁ hG h₀ ≫ k = 0) :
    ∃! d : ModuleCat.of R (f.filteredRangeTargetLayer G₀ G₁) ⟶ A,
      f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀ ≫ d = k := by
  let K := f.filteredRangeTargetLayerIsCokernel F G₀ G₁ hG h₀
  let cofork := CokernelCofork.ofπ k hk
  refine ⟨K.desc cofork, ?_, ?_⟩
  · simpa using K.fac cofork WalkingParallelPair.one
  · intro d hd
    letI := f.filteredRangeTargetLayerProjection_epi F G₀ G₁ hG h₀
    apply (cancel_epi (f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀)).1
    rw [hd]
    exact (by simpa using K.fac cofork WalkingParallelPair.one).symm

/-- The native universal target-layer descent retains the original projection characteristic. -/
def filteredRangeTargetLayerDesc {A : ModuleCat.{uM} R}
    (k : f.filteredRangeCokernel F G₁ (h₀.trans (Submodule.comap_mono hG)) ⟶ A)
    (hk : f.filteredRangeTargetChartInclusion F G₀ G₁ hG h₀ ≫ k = 0) :
    ModuleCat.of R (f.filteredRangeTargetLayer G₀ G₁) ⟶ A :=
  (f.filteredRangeTargetLayerIsCokernel F G₀ G₁ hG h₀).desc (CokernelCofork.ofπ k hk)

/-- The original projection determines the actual native universal descent. -/
@[reassoc]
theorem filteredRangeTargetLayerProjection_desc {A : ModuleCat.{uM} R}
    (k : f.filteredRangeCokernel F G₁ (h₀.trans (Submodule.comap_mono hG)) ⟶ A)
    (hk : f.filteredRangeTargetChartInclusion F G₀ G₁ hG h₀ ≫ k = 0) :
    f.filteredRangeTargetLayerProjection F G₀ G₁ hG h₀ ≫
      f.filteredRangeTargetLayerDesc F G₀ G₁ hG h₀ k hk = k := by
  exact (f.filteredRangeTargetLayerIsCokernel F G₀ G₁ hG h₀).fac
    (CokernelCofork.ofπ k hk) WalkingParallelPair.one

end Target

end LinearMap
