/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeRestartPageCharts
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeStageMaps

/-!
# Pullback squares for cycle stages after restriction

The map from cycle stage `N + k` to stage `k` of the restricted sequence
forms a pullback square over the projection from cycle stage `N` to its page.
Successor pullback squares identify the stage comparison maps and show that
they are epimorphisms.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The original later cycle stage includes in stage `N` through the native
subobject presentations and their actual containment. -/
def nativeRestartStageDrop (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeStage E pq (N + k)).Z ⟶ (nativeStage E pq N).Z :=
  (Subobject.underlyingIso (nativeStage E pq (N + k)).inclusion).inv ≫
    Subobject.ofLE _ _ (nativeCycles_antitone E pq (Nat.le_add_right N k)) ≫
      (Subobject.underlyingIso (nativeStage E pq N).inclusion).hom

/-- The inclusion of the cycle stage at offset `N + k` into stage `N` is a monomorphism. -/
instance nativeRestartStageDrop_mono (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    Mono (nativeRestartStageDrop E pq N k) := by
  let later := nativeStage E pq (N + k)
  let earlier := nativeStage E pq N
  haveI : Mono later.inclusion := later.mono_inclusion
  haveI : Mono earlier.inclusion := earlier.mono_inclusion
  let lateIso := Subobject.underlyingIso later.inclusion
  let earlyIso := Subobject.underlyingIso earlier.inclusion
  let lateSubobject := Subobject.mk later.inclusion
  let earlySubobject := Subobject.mk earlier.inclusion
  have hle : lateSubobject ≤ earlySubobject := nativeCycles_antitone E pq (Nat.le_add_right N k)
  let drop := Subobject.ofLE lateSubobject earlySubobject hle
  haveI : Mono lateIso.inv := inferInstance
  haveI : Mono drop := inferInstance
  haveI : Mono earlyIso.hom := inferInstance
  change Mono (lateIso.inv ≫ drop ≫ earlyIso.hom)
  infer_instance

/-- The inclusion of the cycle stage at offset `N + k` into stage `N` commutes with the inclusions
into the initial page. -/
@[reassoc (attr := simp)]
theorem nativeRestartStageDrop_inclusion
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartStageDrop E pq N k ≫ (nativeStage E pq N).inclusion =
      (nativeStage E pq (N + k)).inclusion := by
  let later := nativeStage E pq (N + k)
  let earlier := nativeStage E pq N
  haveI : Mono later.inclusion := later.mono_inclusion
  haveI : Mono earlier.inclusion := earlier.mono_inclusion
  let lateIso := Subobject.underlyingIso later.inclusion
  let earlyIso := Subobject.underlyingIso earlier.inclusion
  let lateSubobject := Subobject.mk later.inclusion
  let earlySubobject := Subobject.mk earlier.inclusion
  have hle : lateSubobject ≤ earlySubobject := nativeCycles_antitone E pq (Nat.le_add_right N k)
  let drop := Subobject.ofLE lateSubobject earlySubobject hle
  have hEarly : earlyIso.hom ≫ earlier.inclusion = earlySubobject.arrow :=
    Subobject.underlyingIso_hom_comp_eq_mk earlier.inclusion
  have hDrop : drop ≫ earlySubobject.arrow = lateSubobject.arrow := Subobject.ofLE_arrow hle
  have hLate : lateIso.inv ≫ lateSubobject.arrow = later.inclusion :=
    Subobject.underlyingIso_arrow later.inclusion
  change (lateIso.inv ≫ drop ≫ earlyIso.hom) ≫ earlier.inclusion = later.inclusion
  calc
    _ = lateIso.inv ≫ drop ≫ earlyIso.hom ≫ earlier.inclusion := by
      simp only [Category.assoc]
    _ = lateIso.inv ≫ drop ≫ earlySubobject.arrow :=
      congrArg (fun f => lateIso.inv ≫ drop ≫ f) hEarly
    _ = lateIso.inv ≫ lateSubobject.arrow := congrArg (fun f => lateIso.inv ≫ f) hDrop
    _ = _ := hLate

/-- The inclusion of stage `N` into itself is the identity. -/
@[simp]
theorem nativeRestartStageDrop_zero (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    nativeRestartStageDrop E pq N 0 = 𝟙 _ := by
  apply (cancel_mono (nativeStage E pq N).inclusion).1
  simpa only [Nat.add_zero, Category.id_comp] using nativeRestartStageDrop_inclusion E pq N 0

/-- Dropping a native successor first takes its original pullback projection. -/
theorem nativeRestartStageDrop_succ (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartStageDrop E pq N (k + 1) =
      nativeStageTransition E pq (N + k) ≫ nativeRestartStageDrop E pq N k := by
  apply (cancel_mono (nativeStage E pq N).inclusion).1
  rw [nativeRestartStageDrop_inclusion, Category.assoc, nativeRestartStageDrop_inclusion]
  exact (nativeStageTransition_inclusion E pq (N + k)).symm

private theorem pullbackMap_left_square
    {W X Y Z S T : C} (f₁ : W ⟶ S) (f₂ : X ⟶ S) (g₁ : Y ⟶ T) (g₂ : Z ⟶ T)
    (a : W ⟶ Y) (b : X ≅ Z) (d : S ≅ T)
    (hf : f₁ ≫ d.hom = a ≫ g₁) (hg : f₂ ≫ d.hom = b.hom ≫ g₂) :
    IsPullback (pullback.fst f₁ f₂)
      (pullback.map f₁ f₂ g₁ g₂ a b.hom d.hom hf hg) a (pullback.fst g₁ g₂) := by
  let m := pullback.map f₁ f₂ g₁ g₂ a b.hom d.hom hf hg
  have h : IsPullback (pullback.fst f₁ f₂) (pullback.snd f₁ f₂ ≫ b.hom)
      (f₁ ≫ d.hom) g₂ := by
    apply (IsPullback.of_hasPullback f₁ f₂).of_iso
      (Iso.refl _) (Iso.refl _) b d
    · simp
    · simp
    · simp
    · exact hg
  have outer : IsPullback (m ≫ pullback.snd g₁ g₂) (pullback.fst f₁ f₂)
      g₂ (a ≫ g₁) := by
    simpa only [m, pullback.map, pullback.lift_snd, hf] using h.flip
  exact (outer.of_right (by simp [m, pullback.map])
    (IsPullback.of_hasPullback g₁ g₂).flip).flip

/-- A finite restart comparison retains the original epic quotient projection
and is a pullback over the original projection from stage `N`. -/
structure NativeRestartComparison (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) where
  hom : (nativeStage E pq (N + k)).Z ⟶
    (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).Z
  projection_comm : hom ≫
      (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection ≫
        (nativeRestartPageXIso E pq N k).hom = (nativeStage E pq (N + k)).projection
  isPullback : IsPullback (nativeRestartStageDrop E pq N k) hom
    (nativeStage E pq N).projection
      ((nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion ≫
        (nativeRestartPageXIso E pq N 0).hom)

/-- The finite comparison is obtained from native pullback maps and pasting. -/
def nativeRestartStageComparison (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    ∀ k, NativeRestartComparison E pq N k
  | 0 =>
    { hom := (nativeStage E pq N).projection ≫ (nativeRestartPageXIso E pq N 0).inv
      projection_comm := by
        change ((nativeStage E pq N).projection ≫ (nativeRestartPageXIso E pq N 0).inv) ≫
          𝟙 _ ≫ (nativeRestartPageXIso E pq N 0).hom = _
        simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id,
          Category.comp_id, Nat.add_zero]
      isPullback := by
        rw [nativeRestartStageDrop_zero]
        change IsPullback (𝟙 _)
          ((nativeStage E pq N).projection ≫ (nativeRestartPageXIso E pq N 0).inv)
          (nativeStage E pq N).projection (𝟙 _ ≫ (nativeRestartPageXIso E pq N 0).hom)
        exact IsPullback.of_horiz_isIso ⟨by simp [Category.assoc]⟩ }
  | k + 1 =>
    let q := nativeRestartStageComparison E pq N k
    let A := E.page (r₀ + ((N + k : ℕ) : ℤ)) (by omega)
    let B := (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
      ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)
    have hp : (nativeStage E pq (N + k)).projection ≫
        (nativeRestartPageXIso E pq N k).inv = q.hom ≫
          (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection := by
      apply (cancel_mono (nativeRestartPageXIso E pq N k).hom).1
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact q.projection_comm.symm
    have hi : A.iCycles pq ≫ (nativeRestartPageXIso E pq N k).inv =
        (nativeRestartCyclesIso E pq N k).inv ≫ B.iCycles pq :=
      (nativeRestartCyclesIso_inv_iCycles E pq N k).symm
    let m := pullback.map (nativeStage E pq (N + k)).projection (A.iCycles pq)
      (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection
      (B.iCycles pq) q.hom (nativeRestartCyclesIso E pq N k).inv
      (nativeRestartPageXIso E pq N k).inv hp hi
    { hom := m
      projection_comm := by
        let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
        let originalProjection := (nativeStage E pq (N + k)).projection
        let restartProjection := (nativeStage R pq k).projection
        let originalSnd := pullback.snd originalProjection (A.iCycles pq)
        let restartSnd := pullback.snd restartProjection (B.iCycles pq)
        let cycleIso := nativeRestartCyclesIso E pq N k
        let homologyIso := nativeRestartHomologyIso E pq N k
        let pageIso := nativeRestartPageXIso E pq N k
        let nextPageIso := nativeRestartPageXIso E pq N (k + 1)
        let originalStep := (E.iso (r₀ + ((N + k : ℕ) : ℤ))
          (r₀ + ((N + (k + 1) : ℕ) : ℤ)) pq (by omega) (by omega)).hom
        let restartStep := (R.iso ((r₀ + (N : ℤ)) + (k : ℤ))
          ((r₀ + (N : ℤ)) + ((k + 1 : ℕ) : ℤ)) pq (by omega) (by omega)).hom
        let left := pullback.fst originalProjection (A.iCycles pq) ≫ q.hom
        let right := originalSnd ≫ cycleIso.inv
        have hSquare : left ≫ restartProjection = right ≫ B.iCycles pq := by
          change (pullback.fst originalProjection (A.iCycles pq) ≫ q.hom) ≫ restartProjection =
            (pullback.snd originalProjection (A.iCycles pq) ≫ cycleIso.inv) ≫ B.iCycles pq
          have hProjection : originalProjection ≫ pageIso.inv = q.hom ≫ restartProjection := hp
          have hCycles : A.iCycles pq ≫ pageIso.inv = cycleIso.inv ≫ B.iCycles pq := hi
          simp only [Category.assoc, ← hProjection, ← hCycles, pullback.condition_assoc]
        have hSnd : m ≫ restartSnd = originalSnd ≫ cycleIso.inv := by
          change pullback.lift left right hSquare ≫
            pullback.snd restartProjection (B.iCycles pq) = right
          exact pullback.lift_snd left right hSquare
        have hπ : cycleIso.inv ≫ B.homologyπ pq = A.homologyπ pq ≫ homologyIso.inv :=
          nativeRestartCyclesIso_inv_homologyπ E pq N k
        have hStep : restartStep ≫ nextPageIso.hom = homologyIso.hom ≫ originalStep :=
          nativeRestart_iso_hom E pq N k
        have hChart : cycleIso.inv ≫ B.homologyπ pq ≫ restartStep ≫ nextPageIso.hom =
            A.homologyπ pq ≫ originalStep := by
          calc
            _ = (cycleIso.inv ≫ B.homologyπ pq) ≫ (restartStep ≫ nextPageIso.hom) :=
              (Category.assoc _ _ _).symm
            _ = (A.homologyπ pq ≫ homologyIso.inv) ≫ (homologyIso.hom ≫ originalStep) := by
              rw [hπ, hStep]
            _ = A.homologyπ pq ≫ (homologyIso.inv ≫ homologyIso.hom ≫ originalStep) :=
              Category.assoc _ _ _
            _ = _ := congrArg (fun f => A.homologyπ pq ≫ f)
              (Iso.inv_hom_id_assoc homologyIso originalStep)
        change m ≫ (restartSnd ≫ B.homologyπ pq ≫ restartStep) ≫ nextPageIso.hom =
          originalSnd ≫ A.homologyπ pq ≫ originalStep
        calc
          _ = (m ≫ restartSnd) ≫ (B.homologyπ pq ≫ restartStep ≫ nextPageIso.hom) := by
            simp only [Category.assoc]
          _ = (originalSnd ≫ cycleIso.inv) ≫ (B.homologyπ pq ≫ restartStep ≫ nextPageIso.hom) :=
            congrArg (fun f => f ≫ (B.homologyπ pq ≫ restartStep ≫ nextPageIso.hom)) hSnd
          _ = originalSnd ≫ (cycleIso.inv ≫ B.homologyπ pq ≫ restartStep ≫ nextPageIso.hom) :=
            Category.assoc _ _ _
          _ = _ := congrArg (fun f => originalSnd ≫ f) hChart
      isPullback := by
        let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
        let stageMap : (nativeStage E pq (N + (k + 1))).Z ⟶
            (nativeStage R pq (k + 1)).Z := m
        let initialChart : (nativeStage R pq 0).Z ⟶
            (E.page (r₀ + (N : ℤ)) (by omega)).X pq :=
          (nativeRestartPageXIso E pq N 0).hom
        have top : IsPullback (nativeStageTransition E pq (N + k)) stageMap q.hom
            (nativeStageTransition R pq k) :=
          pullbackMap_left_square
            (nativeStage E pq (N + k)).projection (A.iCycles pq)
            (nativeStage R pq k).projection (B.iCycles pq) q.hom
            (nativeRestartCyclesIso E pq N k).symm (nativeRestartPageXIso E pq N k).symm hp hi
        have pasted : IsPullback
            (nativeStageTransition E pq (N + k) ≫ nativeRestartStageDrop E pq N k) stageMap
            (nativeStage E pq N).projection
            (nativeStageTransition R pq k ≫ ((nativeStage R pq k).inclusion ≫ initialChart)) :=
          top.paste_horiz q.isPullback
        have hLeft : nativeStageTransition E pq (N + k) ≫ nativeRestartStageDrop E pq N k =
            nativeRestartStageDrop E pq N (k + 1) :=
          (nativeRestartStageDrop_succ E pq N k).symm
        have hRight : nativeStageTransition R pq k ≫ ((nativeStage R pq k).inclusion ≫ initialChart) =
            (nativeStage R pq (k + 1)).inclusion ≫ initialChart :=
          nativeStageTransition_inclusion_assoc R pq k initialChart
        let square
            (left : (nativeStage E pq (N + (k + 1))).Z ⟶ (nativeStage E pq N).Z)
            (right : (nativeStage R pq (k + 1)).Z ⟶ (E.page (r₀ + (N : ℤ)) (by omega)).X pq) :
            Prop :=
          IsPullback left stageMap (nativeStage E pq N).projection right
        change square (nativeRestartStageDrop E pq N (k + 1))
          ((nativeStage R pq (k + 1)).inclusion ≫ initialChart)
        exact Eq.mp (congrArg₂ square hLeft hRight) pasted }

/-- The comparison is epic because its square is a pullback of the original
epic native projection at stage `N`. -/
instance nativeRestartStageComparison_epi
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    Epi (nativeRestartStageComparison E pq N k).hom :=
  Abelian.epi_snd_of_isLimit _ _ (nativeRestartStageComparison E pq N k).isPullback.isLimit

/-- The stage comparison commutes with the projections to the page at offset `N + k`. -/
@[reassoc (attr := simp)]
theorem nativeRestartStageComparison_projection
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeRestartStageComparison E pq N k).hom ≫
        (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection ≫
          (nativeRestartPageXIso E pq N k).hom = (nativeStage E pq (N + k)).projection :=
  (nativeRestartStageComparison E pq N k).projection_comm

/-- The stage comparison followed by the inclusion into the restarted initial page is the projection
of stage `N` on the cycle stage at offset `N + k`. -/
@[reassoc (attr := simp)]
theorem nativeRestartStageComparison_inclusion
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeRestartStageComparison E pq N k).hom ≫
        (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion ≫
          (nativeRestartPageXIso E pq N 0).hom =
      nativeRestartStageDrop E pq N k ≫ (nativeStage E pq N).projection := by
  simpa only [Category.assoc] using (nativeRestartStageComparison E pq N k).isPullback.w.symm

end CategoryTheory.SpectralSequence
