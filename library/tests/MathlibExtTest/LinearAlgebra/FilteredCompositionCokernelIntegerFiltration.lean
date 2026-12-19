/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelReindex
public import MathlibExtTest.LinearAlgebra.FilteredCompositionCokernelInteger

/-!
# An unbounded integer-indexed composition-cokernel diagram

Below zero, both middle and target filtrations vanish. From zero onward they
are the diagonal and the whole integer module. The first map is strict at
every index. The native composition cokernel is zero below zero and retains
the genuine integer cokernel from zero onward. A shift of indices transports
this profile through the canonical reindexing isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits LinearMap
open FilteredCompositionIntegerDiagonal FilteredCompositionCokernelInteger

namespace FilteredCompositionCokernelIntegerFiltration

/-- The source filtration vanishes at every integer index. -/
def sourceStage (_ : ℤ) : Submodule ℤ ℤ := ⊥

/-- The middle filtration acquires the diagonal at index zero. -/
def middleStage (i : ℤ) : Submodule ℤ (ℤ × ℤ) := if i < 0 then ⊥ else diagonal

/-- The target filtration acquires the whole module at index zero. -/
def targetStage (i : ℤ) : Submodule ℤ ℤ := if i < 0 then ⊥ else ⊤

/-- The source filtration is monotone. -/
lemma sourceStage_monotone : Monotone sourceStage := fun _ _ _ => le_refl _

/-- The diagonal step filtration is monotone. -/
lemma middleStage_monotone : Monotone middleStage := by
  intro i j hij
  by_cases hi : i < 0
  · simp only [middleStage, if_pos hi]
    exact bot_le
  · have hj : ¬j < 0 := by omega
    simp only [middleStage, if_neg hi, if_neg hj]
    exact le_refl _

/-- The target step filtration is monotone. -/
lemma targetStage_monotone : Monotone targetStage := by
  intro i j hij
  by_cases hi : i < 0
  · simp only [targetStage, if_pos hi]
    exact bot_le
  · have hj : ¬j < 0 := by omega
    simp only [targetStage, if_neg hi, if_neg hj]
    exact le_refl _

/-- First-coordinate inclusion preserves each source stage. -/
lemma first_stage_compatible (i : ℤ) : sourceStage i ≤ (middleStage i).comap first := bot_le

/-- First projection preserves every middle and target stage. -/
lemma second_stage_compatible (i : ℤ) : middleStage i ≤ (targetStage i).comap second := by
  by_cases hi : i < 0
  · simp only [middleStage, if_pos hi]
    exact bot_le
  · simpa only [middleStage, targetStage, if_neg hi] using second_compatible

/-- The first factor is strict throughout the unbounded integer filtration. -/
lemma first_stage_strict (i : ℤ) : first.IsStrictAt (sourceStage i) (middleStage i) := by
  by_cases hi : i < 0
  · simp only [sourceStage, middleStage, if_pos hi]
    change (⊥ : Submodule ℤ ℤ).map first = first.range ⊓ ⊥
    simp
  · simpa only [sourceStage, middleStage, if_neg hi, sourceFiltration] using first_strict

/-- The actual native composition-cokernel diagram over all integer indices. -/
def diagram : ℤ ⥤ ModuleCat ℤ :=
  first.compositionCokernelDiagram second sourceStage middleStage targetStage
    sourceStage_monotone middleStage_monotone targetStage_monotone second_stage_compatible

/-- At a nonnegative stage, the native cokernel is the original chosen integer cokernel. -/
def nonnegativeIso (i : ℤ) (hi : ¬i < 0) : diagram.obj i ≅ chosenCokernel := by
  dsimp only [diagram, compositionCokernelDiagram]
  simpa only [sourceStage, middleStage, targetStage, if_neg hi, sourceFiltration,
    targetFiltration] using Iso.refl chosenCokernel

/-- The composite is strict at every negative stage. -/
lemma composite_stage_strict_negative (i : ℤ) (hi : i < 0) :
    (second.comp first).IsStrictAt (sourceStage i) (targetStage i) := by
  simp only [sourceStage, targetStage, if_pos hi]
  change (⊥ : Submodule ℤ ℤ).map (second.comp first) = (second.comp first).range ⊓ ⊥
  simp

/-- Every negative-stage native composition cokernel is zero. -/
lemma diagram_isZero_negative (i : ℤ) (hi : i < 0) : IsZero (diagram.obj i) := by
  exact (first.isStrictAt_comp_iff_isZero_compositionCokernel second
    (sourceStage i) (middleStage i) (targetStage i) (first_stage_compatible i)
    (second_stage_compatible i) (first_stage_strict i)).mp
      (composite_stage_strict_negative i hi)

/-- Every nonnegative-stage cokernel contains the original nonzero chosen point. -/
lemma diagram_not_isZero_nonnegative (i : ℤ) (hi : ¬i < 0) :
    ¬IsZero (diagram.obj i) := by
  intro h
  have hk : IsZero chosenCokernel := h.of_iso (nonnegativeIso i hi).symm
  have hp : cokernel.π comparison = 0 := hk.eq_of_tgt _ _
  have hx := congrArg (fun k => k witness) hp
  change chosenWitness = 0 at hx
  exact chosenWitness_ne_zero hx

/-- The whole unbounded cokernel diagram is nonzero. -/
lemma diagram_not_isZero : ¬IsZero diagram := by
  intro h
  exact diagram_not_isZero_nonnegative 0 (by decide) (h.obj 0)

/-- A genuine monotone shift of the integer filtration indices. -/
def shiftIndex (i : ℤ) : ℤ := i - 2

/-- The index shift preserves the integer order. -/
lemma shiftIndex_monotone : Monotone shiftIndex := by
  intro i j hij
  dsimp only [shiftIndex]
  omega

/-- The actual cokernel diagram formed after shifting the filtration stages. -/
def shiftedDiagram : ℤ ⥤ ModuleCat ℤ :=
  first.compositionCokernelDiagram second
    (sourceStage ∘ shiftIndex) (middleStage ∘ shiftIndex) (targetStage ∘ shiftIndex)
    (sourceStage_monotone.comp shiftIndex_monotone)
    (middleStage_monotone.comp shiftIndex_monotone)
    (targetStage_monotone.comp shiftIndex_monotone)
    (fun i => second_stage_compatible (shiftIndex i))

/-- The canonical reindexing map retains this shifted native diagram. -/
def shiftedDiagramIso : shiftedDiagram ≅ shiftIndex_monotone.functor ⋙ diagram :=
  first.compositionCokernelReindexIso second sourceStage middleStage targetStage
    sourceStage_monotone middleStage_monotone targetStage_monotone
    second_stage_compatible shiftIndex shiftIndex_monotone

/-- The shifted diagram is nonzero at index two, where the original stage is zero. -/
lemma shiftedDiagram_not_isZero_two : ¬IsZero (shiftedDiagram.obj 2) := by
  intro h
  have h0 := h.of_iso (shiftedDiagramIso.app 2).symm
  have hz : IsZero (diagram.obj 0) := by
    simpa only [Functor.comp_obj, shiftIndex, show (2 - 2 : ℤ) = 0 by rfl] using h0
  exact diagram_not_isZero_nonnegative 0 (by decide) hz

end FilteredCompositionCokernelIntegerFiltration
