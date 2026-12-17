/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeRestartStageComparison
public import MathlibExt.CategoryTheory.Abelian.EpiSubobjectCorrespondence

/-!
# Cycle and boundary images after a finite page restriction

Restrict the cycle and boundary subobjects at offset `N + k` to cycle stage
`N` in the initial page. Their images under the page projection at stage
`N` are the cycle and boundary subobjects at offset `k` of the restricted
sequence. The corresponding preimages contain the kernel of that projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Original later cycles, pulled back to the original stage-`N` cycle object. -/
def nativeRestartCycleInput (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    Subobject (nativeCycles E pq N : C) :=
  (Subobject.pullback (nativeCycles E pq N).arrow).obj (nativeCycles E pq (N + k))

/-- Original later boundaries, pulled back to that same original cycle object. -/
def nativeRestartBoundaryInput (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    Subobject (nativeCycles E pq N : C) :=
  (Subobject.pullback (nativeCycles E pq N).arrow).obj (nativeBoundaries E pq (N + k))

/-- The original stage inclusion, in the canonical subobject representative at `N`. -/
def nativeRestartCycleInclusion (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeStage E pq (N + k)).Z ⟶ (nativeCycles E pq N : C) :=
  nativeRestartStageDrop E pq N k ≫
    (Subobject.underlyingIso (nativeStage E pq N).inclusion).inv

/-- The inclusion of the cycle stage at offset `N + k` into the cycles at offset `N` is a
monomorphism. -/
instance nativeRestartCycleInclusion_mono
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    Mono (nativeRestartCycleInclusion E pq N k) := by
  let s := nativeStage E pq N
  let chart : (nativeCycles E pq N : C) ≅ s.Z := Subobject.underlyingIso s.inclusion
  let drop := nativeRestartStageDrop E pq N k
  haveI : Mono drop := nativeRestartStageDrop_mono E pq N k
  haveI : Mono chart.inv := inferInstance
  change Mono (drop ≫ chart.inv)
  infer_instance

/-- The inclusion of the cycle stage at offset `N + k` into the cycles at offset `N` commutes with
the inclusions into the initial page. -/
@[reassoc (attr := simp)]
theorem nativeRestartCycleInclusion_arrow
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartCycleInclusion E pq N k ≫ (nativeCycles E pq N).arrow =
      (nativeStage E pq (N + k)).inclusion := by
  simp only [nativeRestartCycleInclusion, nativeCycles, Category.assoc,
    Subobject.underlyingIso_arrow, nativeRestartStageDrop_inclusion]

/-- On the cycle stage at offset `N + k`, the projection from the cycles at offset `N` to their page
is the projection of stage `N`. -/
@[reassoc (attr := simp)]
theorem nativeRestartCycleInclusion_projection
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartCycleInclusion E pq N k ≫ nativeFinitePageProjection E pq N =
      nativeRestartStageDrop E pq N k ≫ (nativeStage E pq N).projection := by
  let s := nativeStage E pq N
  let chart : (nativeCycles E pq N : C) ≅ s.Z := Subobject.underlyingIso s.inclusion
  let drop := nativeRestartStageDrop E pq N k
  change (drop ≫ chart.inv) ≫ (chart.hom ≫ s.projection) = drop ≫ s.projection
  calc
    _ = drop ≫ (chart.inv ≫ chart.hom ≫ s.projection) := Category.assoc _ _ _
    _ = _ := congrArg (fun f => drop ≫ f) (Iso.inv_hom_id_assoc chart s.projection)

/-- The pulled-back cycle subobject is represented by its original stage inclusion. -/
theorem nativeRestartCycleInput_eq_mk
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartCycleInput E pq N k = Subobject.mk (nativeRestartCycleInclusion E pq N k) := by
  have h : nativeCycles E pq (N + k) =
      (Subobject.«exists» (nativeCycles E pq N).arrow).obj
        (Subobject.mk (nativeRestartCycleInclusion E pq N k)) := by
    change Subobject.mk (nativeStage E pq (N + k)).inclusion = _
    rw [Subobject.exists_mk_eq_imageSubobject, nativeRestartCycleInclusion_arrow,
      imageSubobject_mono]
  change (Subobject.pullback (nativeCycles E pq N).arrow).obj _ = _
  rw [h, Subobject.pullback_exists_eq_self_of_mono]

/-- The original boundary is the original stage kernel pushed through its monic inclusion. -/
theorem nativeStage_inclusion_exists_kernel
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (Subobject.«exists» (nativeStage E pq k).inclusion).obj
        (kernelSubobject (nativeStage E pq k).projection) = nativeBoundaries E pq k := by
  rw [Subobject.exists_eq_mk_of_mono]
  change Subobject.mk ((kernelSubobject (nativeStage E pq k).projection).arrow ≫
      (nativeStage E pq k).inclusion) =
    Subobject.mk (kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion)
  apply Subobject.mk_eq_mk_of_comm _ _ (kernelSubobjectIso (nativeStage E pq k).projection)
  simp only [Category.assoc, kernelSubobject_arrow_assoc]

/-- The pulled-back boundary is the actual original stage kernel, included into stage `N`. -/
theorem nativeRestartBoundaryInput_eq_exists_kernel
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartBoundaryInput E pq N k =
      (Subobject.«exists» (nativeRestartCycleInclusion E pq N k)).obj
        (kernelSubobject (nativeStage E pq (N + k)).projection) := by
  have h : (Subobject.«exists» (nativeCycles E pq N).arrow).obj
      ((Subobject.«exists» (nativeRestartCycleInclusion E pq N k)).obj
        (kernelSubobject (nativeStage E pq (N + k)).projection)) =
      nativeBoundaries E pq (N + k) := by
    rw [← Subobject.exists_comp, nativeRestartCycleInclusion_arrow]
    exact nativeStage_inclusion_exists_kernel E pq (N + k)
  change (Subobject.pullback (nativeCycles E pq N).arrow).obj _ = _
  rw [← h, Subobject.pullback_exists_eq_self_of_mono]

/-- The original stage-`N` boundary is exactly the kernel of the same fixed
epimorphism used in all finite restart images. -/
theorem nativeRestartBoundaryInput_zero_eq_kernel
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    nativeRestartBoundaryInput E pq N 0 = kernelSubobject (nativeFinitePageProjection E pq N) := by
  unfold nativeRestartBoundaryInput
  rw [Nat.add_zero, ← nativeStage_inclusion_exists_kernel E pq N]
  let s := nativeStage E pq N
  let cyclesToStage : (nativeCycles E pq N : C) ⟶ s.Z :=
    (Subobject.underlyingIso s.inclusion).hom
  let stageKernel := kernelSubobject s.projection
  let boundaryInPage := (Subobject.«exists» s.inclusion).obj stageKernel
  have hArrow : (nativeCycles E pq N).arrow = cyclesToStage ≫ s.inclusion :=
    (Subobject.underlyingIso_hom_comp_eq_mk s.inclusion).symm
  change (Subobject.pullback (nativeCycles E pq N).arrow).obj boundaryInPage =
    kernelSubobject (nativeFinitePageProjection E pq N)
  calc
    _ = (Subobject.pullback (cyclesToStage ≫ s.inclusion)).obj boundaryInPage :=
      congrArg (fun f => (Subobject.pullback f).obj boundaryInPage) hArrow
    _ = (Subobject.pullback cyclesToStage).obj
          ((Subobject.pullback s.inclusion).obj boundaryInPage) :=
      Subobject.pullback_comp cyclesToStage s.inclusion boundaryInPage
    _ = (Subobject.pullback cyclesToStage).obj stageKernel :=
      congrArg (fun x => (Subobject.pullback cyclesToStage).obj x)
        (Subobject.pullback_exists_eq_self_of_mono s.inclusion stageKernel)
    _ = kernelSubobject (cyclesToStage ≫ s.projection) :=
      Subobject.pullback_kernelSubobject s.projection cyclesToStage
    _ = _ := rfl

/-- Native all-stage boundary containment earns kernel containment for every
pulled-back cycle stage. -/
theorem nativeRestartCycleInput_contains_kernel
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    kernelSubobject (nativeFinitePageProjection E pq N) ≤ nativeRestartCycleInput E pq N k := by
  rw [← nativeRestartBoundaryInput_zero_eq_kernel]
  change (Subobject.pullback (nativeCycles E pq N).arrow).obj (nativeBoundaries E pq N) ≤
    (Subobject.pullback (nativeCycles E pq N).arrow).obj (nativeCycles E pq (N + k))
  exact (Subobject.existsPullbackAdj (nativeCycles E pq N).arrow).gc.monotone_u
    (nativeBoundaries_le_cycles_all E pq N (N + k))

/-- Native finite-boundary monotonicity earns the same kernel containment for
every pulled-back boundary stage. -/
theorem nativeRestartBoundaryInput_contains_kernel
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    kernelSubobject (nativeFinitePageProjection E pq N) ≤ nativeRestartBoundaryInput E pq N k := by
  rw [← nativeRestartBoundaryInput_zero_eq_kernel]
  change (Subobject.pullback (nativeCycles E pq N).arrow).obj (nativeBoundaries E pq N) ≤
    (Subobject.pullback (nativeCycles E pq N).arrow).obj (nativeBoundaries E pq (N + k))
  exact (Subobject.existsPullbackAdj (nativeCycles E pq N).arrow).gc.monotone_u
    (nativeBoundaries_monotone E pq (Nat.le_add_right N k))

/-- The finite restarted native cycle stage is the image of the original cycle
stage through the actual stage-`N` projection. -/
theorem nativeRestartCycles_eq_image
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (Subobject.«exists» (nativeRestartPageXIso E pq N 0).hom).obj
        (nativeCycles (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k) =
      (Subobject.«exists» (nativeFinitePageProjection E pq N)).obj
        (nativeRestartCycleInput E pq N k) := by
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  letI : StrongEpi (nativeRestartStageComparison E pq N k).hom := strongEpi_of_epi _
  calc
    _ = imageSubobject ((nativeStage R pq k).inclusion ≫
          (nativeRestartPageXIso E pq N 0).hom) := by
      change (Subobject.«exists» (nativeRestartPageXIso E pq N 0).hom).obj
        (Subobject.mk (nativeStage R pq k).inclusion) = _
      rw [Subobject.exists_mk_eq_imageSubobject]
    _ = imageSubobject ((nativeRestartStageComparison E pq N k).hom ≫
        ((nativeStage R pq k).inclusion ≫ (nativeRestartPageXIso E pq N 0).hom)) :=
      (imageSubobject_comp_of_strongEpi (nativeRestartStageComparison E pq N k).hom _).symm
    _ = imageSubobject (nativeRestartStageDrop E pq N k ≫ (nativeStage E pq N).projection) := by
      rw [nativeRestartStageComparison_inclusion]
    _ = imageSubobject
        (nativeRestartCycleInclusion E pq N k ≫ nativeFinitePageProjection E pq N) := by
      rw [nativeRestartCycleInclusion_projection]
    _ = _ := by
      rw [nativeRestartCycleInput_eq_mk, Subobject.exists_mk_eq_imageSubobject]

/-- The original later stage kernel is the pullback of the restarted stage
kernel along the earned epic comparison map. -/
theorem nativeRestartStage_kernel_pullback
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (Subobject.pullback (nativeRestartStageComparison E pq N k).hom).obj
      (kernelSubobject (nativeStage
        (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection) =
        kernelSubobject (nativeStage E pq (N + k)).projection := by
  rw [Subobject.pullback_kernelSubobject]
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  let comparison := (nativeRestartStageComparison E pq N k).hom
  let restartProjection := (nativeStage R pq k).projection
  let chart := nativeRestartPageXIso E pq N k
  let projection := comparison ≫ restartProjection
  have hProjection : projection ≫ chart.hom = (nativeStage E pq (N + k)).projection :=
    (Category.assoc comparison restartProjection chart.hom).trans
      (nativeRestartStageComparison_projection E pq N k)
  haveI : Mono chart.hom := inferInstance
  change kernelSubobject projection = kernelSubobject (nativeStage E pq (N + k)).projection
  calc
    _ = kernelSubobject (projection ≫ chart.hom) := (kernelSubobject_comp_mono projection chart.hom).symm
    _ = _ := congrArg (fun f => kernelSubobject f) hProjection

/-- The finite restarted native boundary stage is the image of the original
boundary stage through that same original projection. -/
theorem nativeRestartBoundaries_eq_image
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (Subobject.«exists» (nativeRestartPageXIso E pq N 0).hom).obj
        (nativeBoundaries (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k) =
      (Subobject.«exists» (nativeFinitePageProjection E pq N)).obj
        (nativeRestartBoundaryInput E pq N k) := by
  symm
  calc
    _ = (Subobject.«exists» (nativeFinitePageProjection E pq N)).obj
        ((Subobject.«exists» (nativeRestartCycleInclusion E pq N k)).obj
          (kernelSubobject (nativeStage E pq (N + k)).projection)) := by
      rw [nativeRestartBoundaryInput_eq_exists_kernel]
    _ = (Subobject.«exists»
        (nativeRestartCycleInclusion E pq N k ≫ nativeFinitePageProjection E pq N)).obj
          (kernelSubobject (nativeStage E pq (N + k)).projection) :=
      (Subobject.exists_comp _ _ _).symm
    _ = (Subobject.«exists»
        (nativeRestartStageDrop E pq N k ≫ (nativeStage E pq N).projection)).obj
          (kernelSubobject (nativeStage E pq (N + k)).projection) := by
      rw [nativeRestartCycleInclusion_projection]
    _ = (Subobject.«exists» ((nativeRestartStageComparison E pq N k).hom ≫
        ((nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion ≫
          (nativeRestartPageXIso E pq N 0).hom))).obj
            (kernelSubobject (nativeStage E pq (N + k)).projection) := by
      rw [nativeRestartStageComparison_inclusion]
    _ = (Subobject.«exists» (nativeRestartPageXIso E pq N 0).hom).obj
        ((Subobject.«exists»
          (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion).obj
            ((Subobject.«exists» (nativeRestartStageComparison E pq N k).hom).obj
              (kernelSubobject (nativeStage E pq (N + k)).projection))) := by
      rw [Subobject.exists_comp, Subobject.exists_comp]
    _ = (Subobject.«exists» (nativeRestartPageXIso E pq N 0).hom).obj
        ((Subobject.«exists»
          (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion).obj
            (kernelSubobject (nativeStage
              (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection)) := by
      rw [← nativeRestartStage_kernel_pullback, Subobject.exists_pullback_eq_of_epi]
    _ = _ := by rw [nativeStage_inclusion_exists_kernel]

end CategoryTheory.SpectralSequence
