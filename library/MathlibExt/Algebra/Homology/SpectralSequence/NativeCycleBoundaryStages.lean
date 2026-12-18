/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Subobject.Lattice
meta import Lean.Elab.Tactic.Omega

/-! # Native cycle and boundary stages inside the initial spectral page -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A finite cycle stage is monic in the original initial page and projects
epically to its actual native spectral page. -/
structure NativeStage (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) where
  Z : C
  inclusion : Z ⟶ (E.page (r₀ + (0 : ℕ)) (by omega)).X pq
  mono_inclusion : Mono inclusion
  projection : Z ⟶ (E.page (r₀ + (k : ℤ)) (by omega)).X pq
  epi_projection : Epi projection

attribute [instance] NativeStage.mono_inclusion NativeStage.epi_projection

/-- Native successor homology determines all finite cycle stages. The next
stage pulls back the actual cycles inclusion along the original epic projection. -/
def nativeStage (E : SpectralSequence C c r₀) (pq : κ) : ∀ k, NativeStage E pq k
  | 0 =>
    { Z := (E.page (r₀ + (0 : ℕ)) (by omega)).X pq
      inclusion := 𝟙 _
      mono_inclusion := inferInstance
      projection := 𝟙 _
      epi_projection := inferInstance }
  | k + 1 =>
    let s := nativeStage E pq k
    let K := E.page (r₀ + (k : ℤ)) (by omega)
    { Z := pullback s.projection (K.iCycles pq)
      inclusion := pullback.fst _ _ ≫ s.inclusion
      mono_inclusion := by infer_instance
      projection := pullback.snd _ _ ≫ K.homologyπ pq ≫
        (E.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) pq
          (by omega) (by omega)).hom
      epi_projection := by infer_instance }

/-- The actual finite-stage inclusion is monic in the initial page. -/
instance nativeStage_inclusion_mono (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Mono (nativeStage E pq k).inclusion := (nativeStage E pq k).mono_inclusion

/-- The actual native finite-stage projection is epic. -/
instance nativeStage_projection_epi (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Epi (nativeStage E pq k).projection := (nativeStage E pq k).epi_projection

/-- The next cycle stage includes into the preceding stage by the original pullback projection. -/
def nativeStageTransition (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeStage E pq (k + 1)).Z ⟶ (nativeStage E pq k).Z :=
  pullback.fst _ _

@[reassoc (attr := simp)]
theorem nativeStageTransition_inclusion (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeStageTransition E pq k ≫ (nativeStage E pq k).inclusion =
      (nativeStage E pq (k + 1)).inclusion := rfl

/-- The native cycle subobject at a finite page offset. -/
def nativeCycles (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Subobject ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) :=
  Subobject.mk (nativeStage E pq k).inclusion

/-- The native finite boundary subobject is the actual kernel of the stage
projection, read through its original initial-page inclusion. -/
def nativeBoundaries (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    Subobject ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) :=
  Subobject.mk (kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion)

@[simp]
theorem nativeCycles_zero (E : SpectralSequence C c r₀) (pq : κ) :
    nativeCycles E pq 0 = ⊤ := by
  change Subobject.mk (𝟙 _) = ⊤
  exact Subobject.mk_eq_top_of_isIso _

@[simp]
theorem nativeBoundaries_zero (E : SpectralSequence C c r₀) (pq : κ) :
    nativeBoundaries E pq 0 = ⊥ := by
  apply Subobject.mk_eq_bot_iff_zero.2
  change kernel.ι (𝟙 _) ≫ 𝟙 _ = 0
  exact kernel.condition _

/-- The actual native cycle subobjects are nested decreasing. -/
theorem nativeCycles_succ_le (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeCycles E pq (k + 1) ≤ nativeCycles E pq k :=
  Subobject.mk_le_mk_of_comm (nativeStageTransition E pq k) rfl

theorem nativeCycles_antitone (E : SpectralSequence C c r₀) (pq : κ) :
    Antitone (nativeCycles E pq) := antitone_nat_of_succ_le (nativeCycles_succ_le E pq)

/-- Every finite boundary subobject lies in its actual finite cycle subobject. -/
theorem nativeBoundaries_le_cycles (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundaries E pq k ≤ nativeCycles E pq k :=
  Subobject.mk_le_mk_of_comm (kernel.ι (nativeStage E pq k).projection) rfl

/-- Earlier boundaries lift into the next cycle pullback with zero cycles component. -/
def nativeBoundaryStepLift (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    kernel (nativeStage E pq k).projection ⟶ (nativeStage E pq (k + 1)).Z :=
  pullback.lift (kernel.ι (nativeStage E pq k).projection) 0 (by simp)

@[reassoc (attr := simp)]
theorem nativeBoundaryStepLift_projection
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundaryStepLift E pq k ≫ (nativeStage E pq (k + 1)).projection = 0 := by
  change nativeBoundaryStepLift E pq k ≫
    (pullback.snd _ _ ≫ (E.page (r₀ + (k : ℤ)) (by omega)).homologyπ pq ≫ _) = 0
  simp only [nativeBoundaryStepLift, pullback.lift_snd_assoc, zero_comp]

/-- The original earlier boundary kernel maps to the next native boundary kernel. -/
def nativeBoundaryStepMap (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    kernel (nativeStage E pq k).projection ⟶ kernel (nativeStage E pq (k + 1)).projection :=
  kernel.lift _ (nativeBoundaryStepLift E pq k) (nativeBoundaryStepLift_projection E pq k)

@[reassoc (attr := simp)]
theorem nativeBoundaryStepMap_inclusion (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundaryStepMap E pq k ≫ kernel.ι (nativeStage E pq (k + 1)).projection ≫
        (nativeStage E pq (k + 1)).inclusion =
      kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion := by
  simp only [nativeBoundaryStepMap, kernel.lift_ι_assoc]
  change nativeBoundaryStepLift E pq k ≫ (pullback.fst _ _ ≫ _) = _
  simp only [nativeBoundaryStepLift, pullback.lift_fst_assoc]

/-- The actual native finite boundaries are nested increasing. -/
theorem nativeBoundaries_succ_le (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    nativeBoundaries E pq k ≤ nativeBoundaries E pq (k + 1) :=
  Subobject.mk_le_mk_of_comm (nativeBoundaryStepMap E pq k)
    (nativeBoundaryStepMap_inclusion E pq k)

theorem nativeBoundaries_monotone (E : SpectralSequence C c r₀) (pq : κ) :
    Monotone (nativeBoundaries E pq) := monotone_nat_of_le_succ (nativeBoundaries_succ_le E pq)

/-- Each original finite boundary lies in every actual native cycle stage. -/
theorem nativeBoundaries_le_cycles_all
    (E : SpectralSequence C c r₀) (pq : κ) (i j : ℕ) :
    nativeBoundaries E pq i ≤ nativeCycles E pq j :=
  (nativeBoundaries_monotone E pq (Nat.le_max_left i j)).trans
    ((nativeBoundaries_le_cycles E pq (max i j)).trans
      (nativeCycles_antitone E pq (Nat.le_max_right i j)))

end CategoryTheory.SpectralSequence
