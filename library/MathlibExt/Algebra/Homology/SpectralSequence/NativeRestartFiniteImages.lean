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
# Finite cycle and boundary images after native starting-page restriction

Pull back the original stage `N + k` cycles and boundaries to the original cycle
object at stage `N`. Their images through the actual finite-page projection are
the restarted native cycle and boundary subobjects, in the original page `r₀ + N`.

The finite comparison pullback earns the necessary epimorphisms. The kernel of
the same original projection lies in each pulled-back cycle and boundary stage,
by the native all-stage containment and boundary monotonicity laws. Every
equation is finite; no image/limit exchange or infinity quotient is assumed.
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

instance nativeRestartCycleInclusion_mono
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    Mono (nativeRestartCycleInclusion E pq N k) := by
  dsimp [nativeRestartCycleInclusion]
  infer_instance

@[reassoc (attr := simp)]
theorem nativeRestartCycleInclusion_arrow
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartCycleInclusion E pq N k ≫ (nativeCycles E pq N).arrow =
      (nativeStage E pq (N + k)).inclusion := by
  simp only [nativeRestartCycleInclusion, nativeCycles, Category.assoc,
    Subobject.underlyingIso_arrow, nativeRestartStageDrop_inclusion]

@[reassoc (attr := simp)]
theorem nativeRestartCycleInclusion_projection
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartCycleInclusion E pq N k ≫ nativeFinitePageProjection E pq N =
      nativeRestartStageDrop E pq N k ≫ (nativeStage E pq N).projection := by
  simp only [nativeRestartCycleInclusion, nativeFinitePageProjection,
    Category.assoc, Iso.inv_hom_id_assoc]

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
  have ha : (nativeCycles E pq N).arrow =
      (Subobject.underlyingIso (nativeStage E pq N).inclusion).hom ≫
        (nativeStage E pq N).inclusion :=
    (Subobject.underlyingIso_hom_comp_eq_mk (nativeStage E pq N).inclusion).symm
  rw [ha, Subobject.pullback_comp, Subobject.pullback_exists_eq_self_of_mono]
  change (Subobject.pullback (Subobject.underlyingIso (nativeStage E pq N).inclusion).hom).obj
      (kernelSubobject (nativeStage E pq N).projection) =
    kernelSubobject ((Subobject.underlyingIso (nativeStage E pq N).inclusion).hom ≫
      (nativeStage E pq N).projection)
  rw [Subobject.pullback_kernelSubobject]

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
  letI : StrongEpi (nativeRestartStageComparison E pq N k).hom := strongEpi_of_epi _
  calc
    _ = imageSubobject
        ((nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion ≫
          (nativeRestartPageXIso E pq N 0).hom) := by
      change (Subobject.«exists» (nativeRestartPageXIso E pq N 0).hom).obj
        (Subobject.mk (nativeStage
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion) = _
      rw [Subobject.exists_mk_eq_imageSubobject]
    _ = imageSubobject ((nativeRestartStageComparison E pq N k).hom ≫
        ((nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion ≫
          (nativeRestartPageXIso E pq N 0).hom)) :=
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
  have h : ((nativeRestartStageComparison E pq N k).hom ≫
      (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection) ≫
        (nativeRestartPageXIso E pq N k).hom = (nativeStage E pq (N + k)).projection := by
    simpa only [Category.assoc] using nativeRestartStageComparison_projection E pq N k
  rw [← h, kernelSubobject_comp_mono]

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
