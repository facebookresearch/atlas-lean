/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMapFaceShape
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shape of a face in the crossing-segment trapezoidal map: tests

A single rising segment is in general position, so the face below its middle has trapezoidal
bounds; the vertical line through that face then shows that the face misses the point above the
segment. Two horizontal segments, one ending at the abscissa where the other starts, have two
events with the same abscissa: they are not in general position, yet the general theorem still
gives trapezoidal bounds, for instance for the face above the first segment.
-/

open Set Cslib.Algorithms.Lean.Geometry Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap

noncomputable section

local notation "Pt" => ℝ × ℝ
local notation "Seg" => Pt × Pt

private theorem segment_subset_square {a b : Pt} (ha : a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : segment ℝ a b ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
  ((convex_Icc 0 1).prod (convex_Icc 0 1)).segment_subset ha hb

/-! ### One rising segment, in general position -/

private def rising : Seg := ((1 / 4, 1 / 4), (3 / 4, 3 / 4))

private theorem mem_rising {p : Pt} :
    p ∈ segment ℝ rising.1 rising.2 ↔ 1 / 4 ≤ p.1 ∧ p.1 ≤ 3 / 4 ∧ p.2 = p.1 := by
  have hl (x : ℝ) : lineY rising.1 rising.2 x = x := by
    simp only [rising, lineY]
    ring
  rw [mem_segment_iff_lineY (by norm_num [rising]), hl]
  simp [rising]

private theorem events_rising {e : Pt} (he : e ∈ events {rising}) :
    e = rising.1 ∨ e = rising.2 := by
  rcases mem_events_iff.mp he with ⟨s, hs, he⟩ | ⟨s, hs, t, ht, hst, -, -⟩
  · rw [Finset.mem_singleton] at hs
    subst hs
    exact he
  · rw [Finset.mem_singleton] at hs ht
    exact absurd (hs.trans ht.symm) hst

private theorem rising_inGeneralPosition : InGeneralPosition {rising} where
  ordered s hs := by
    rw [Finset.mem_singleton.mp hs]
    norm_num [rising]
  inside s hs := by
    rw [Finset.mem_singleton.mp hs]
    exact segment_subset_square (by norm_num [rising]) (by norm_num [rising])
  uniqueMeet s hs t ht hst :=
    absurd ((Finset.mem_singleton.mp hs).trans (Finset.mem_singleton.mp ht).symm) hst
  meetKind s hs t ht hst :=
    absurd ((Finset.mem_singleton.mp hs).trans (Finset.mem_singleton.mp ht).symm) hst
  noTriple s hs t ht _ _ hst _ _ :=
    absurd ((Finset.mem_singleton.mp hs).trans (Finset.mem_singleton.mp ht).symm) hst
  distinctX := by
    intro e he f hf hef
    rcases events_rising he with rfl | rfl <;> rcases events_rising hf with rfl | rfl
    · rfl
    · norm_num [rising] at hef
    · norm_num [rising] at hef
    · rfl

-- The point below the middle of the segment is off the segment and off both walls.
private theorem below_free : ((1 / 2, 1 / 8) : Pt) ∈ freeRegion {rising} := by
  refine ⟨by norm_num, ?_⟩
  rintro (h | h)
  · obtain ⟨s, hs, hp⟩ := mem_iUnion₂.mp h
    rw [Finset.mem_singleton.mp hs, mem_rising] at hp
    norm_num at hp
  · obtain ⟨e, he, -, hx, -⟩ := mem_iUnion₂.mp h
    rcases events_rising he with rfl | rfl <;> norm_num [rising] at hx

private theorem below_face : connectedComponentIn (freeRegion {rising}) (1 / 2, 1 / 8) ∈
    (trapezoidalMap {rising}).faces :=
  ⟨_, below_free, rfl⟩

example : HasTrapezoidalBounds {rising}
    (connectedComponentIn (freeRegion {rising}) (1 / 2, 1 / 8)) :=
  face_hasTrapezoidalBounds rising_inGeneralPosition below_face

-- The face is a strip over an interval of abscissas, so with `(1/2, 7/8)` it would contain the
-- point `(1/2, 1/2)` of the segment in between.
example : ((1 / 2, 7 / 8) : Pt) ∉ connectedComponentIn (freeRegion {rising}) (1 / 2, 1 / 8) := by
  intro hq
  obtain ⟨-, -, -, -, l, r, a, b, -, -, -, hF⟩ :=
    face_hasTrapezoidalBounds rising_inGeneralPosition below_face
  have hp := mem_connectedComponentIn below_free
  rw [hF] at hp hq
  simp only [mem_ofPred_eq, mem_Ioo] at hp hq
  have hmid :
      ((1 / 2, 1 / 2) : Pt) ∈ connectedComponentIn (freeRegion {rising}) (1 / 2, 1 / 8) := by
    rw [hF]
    simp only [mem_ofPred_eq, mem_Ioo]
    exact ⟨hp.1, by linarith [hp.2.1], by linarith [hq.2.2]⟩
  refine (connectedComponentIn_subset _ _ hmid).2 (Or.inl ?_)
  exact mem_iUnion₂.mpr ⟨rising, Finset.mem_singleton_self _, mem_rising.mpr (by norm_num)⟩

/-! ### Two events with one abscissa -/

private def lowStep : Seg := ((1 / 4, 1 / 4), (1 / 2, 1 / 4))
private def highStep : Seg := ((1 / 2, 3 / 4), (3 / 4, 3 / 4))
private def steps : Finset Seg := {lowStep, highStep}

private theorem mem_lowStep {p : Pt} (hp : p ∈ segment ℝ lowStep.1 lowStep.2) : p.2 = 1 / 4 := by
  rw [((mem_segment_iff_lineY (by norm_num [lowStep])).mp hp).2.2]
  simp [lineY, lowStep]

private theorem mem_highStep {p : Pt} (hp : p ∈ segment ℝ highStep.1 highStep.2) :
    p.2 = 3 / 4 := by
  rw [((mem_segment_iff_lineY (by norm_num [highStep])).mp hp).2.2]
  simp [lineY, highStep]

private theorem mem_steps {s : Seg} (hs : s ∈ steps) : s = lowStep ∨ s = highStep := by
  simpa [steps] using hs

-- The two segments are disjoint, so the conditions on meeting points hold vacuously.
private theorem not_meet {s t : Seg} (hs : s ∈ steps) (ht : t ∈ steps) (hst : s ≠ t) {p : Pt}
    (hps : p ∈ segment ℝ s.1 s.2) (hpt : p ∈ segment ℝ t.1 t.2) : False := by
  rcases mem_steps hs with rfl | rfl <;> rcases mem_steps ht with rfl | rfl
  · exact hst rfl
  · linarith [mem_lowStep hps, mem_highStep hpt]
  · linarith [mem_highStep hps, mem_lowStep hpt]
  · exact hst rfl

-- `lowStep` ends at `(1/2, 1/4)` and `highStep` starts at `(1/2, 3/4)`.
example : ¬ InGeneralPosition steps := by
  intro h
  have he₁ : lowStep.2 ∈ events steps :=
    mem_events_iff.mpr (Or.inl ⟨lowStep, by simp [steps], Or.inr rfl⟩)
  have he₂ : highStep.1 ∈ events steps :=
    mem_events_iff.mpr (Or.inl ⟨highStep, by simp [steps], Or.inl rfl⟩)
  have := h.distinctX he₁ he₂ (by norm_num [lowStep, highStep])
  norm_num [lowStep, highStep] at this

private theorem events_steps {e : Pt} (he : e ∈ events steps) :
    e = lowStep.1 ∨ e = lowStep.2 ∨ e = highStep.1 ∨ e = highStep.2 := by
  rcases mem_events_iff.mp he with ⟨s, hs, he⟩ | ⟨s, hs, t, ht, hst, hes, het⟩
  · rcases mem_steps hs with rfl | rfl
    · rcases he with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
    · rcases he with he | he
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr he))
  · exact (not_meet hs ht hst hes het).elim

-- Above `lowStep`, between its endpoint walls: off both segments and off every wall.
private theorem above_free : ((3 / 8, 1 / 2) : Pt) ∈ freeRegion steps := by
  refine ⟨by norm_num, ?_⟩
  rintro (h | h)
  · obtain ⟨s, hs, hp⟩ := mem_iUnion₂.mp h
    rcases mem_steps hs with rfl | rfl
    · linarith [mem_lowStep hp]
    · linarith [mem_highStep hp]
  · obtain ⟨e, he, -, hx, -⟩ := mem_iUnion₂.mp h
    rcases events_steps he with rfl | rfl | rfl | rfl <;> norm_num [lowStep, highStep] at hx

example : HasTrapezoidalBounds steps (connectedComponentIn (freeRegion steps) (3 / 8, 1 / 2)) :=
  face_hasTrapezoidalBounds_of_meetKind
    (fun s hs ↦ by rcases mem_steps hs with rfl | rfl <;> norm_num [lowStep, highStep])
    (fun s hs ↦ by
      rcases mem_steps hs with rfl | rfl <;>
        exact segment_subset_square (by norm_num [lowStep, highStep])
          (by norm_num [lowStep, highStep]))
    (fun s hs t ht hst ↦ by
      intro p hp q hq
      exact (not_meet hs ht hst hp.1 hp.2).elim)
    (fun s hs t ht hst p hp ↦ (not_meet hs ht hst hp.1 hp.2).elim)
    ⟨_, above_free, rfl⟩
