/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultipleChoiceSchedulingWithinIntervalsInstance) :
    multipleChoiceSchedulingWithinIntervalsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipleChoiceSchedulingWithinIntervalsFeasible i := by
  simp [multipleChoiceSchedulingWithinIntervalsDec, bitDecode_bitEncode]

/-- With unit tasks at distinct start times, at most one task runs at any time. -/
private theorem distinct_starts (i : MultipleChoiceSchedulingWithinIntervalsInstance)
    (hl : i.2.1 = 1) (s : Fin i.2.2.length → ℕ) (hs : Function.Injective s) (u : ℕ) :
    (Finset.univ.filter fun t => s t ≤ u ∧ u < s t + i.2.1).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => hs ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl] at ha hb
  omega

/-- One processor, unit tasks, permissible intervals `ivs`. -/
private abbrev one (ivs : List (List (ℕ × ℕ))) : MultipleChoiceSchedulingWithinIntervalsInstance :=
  (1, 1, ivs)

/-- Task `0` runs in `[0, 1]` and task `1` at `1`, inside `[0, 2]`. -/
private theorem staggered :
    MultipleChoiceSchedulingWithinIntervalsFeasible (one [[(0, 1)], [(0, 2)]]) :=
  ⟨fun t => t, distinct_starts _ rfl _ Fin.val_injective, by decide⟩

/-- A second permissible interval gives task `1` another place to run. -/
private theorem second_choice :
    MultipleChoiceSchedulingWithinIntervalsFeasible (one [[(0, 1)], [(0, 1), (5, 6)]]) :=
  ⟨fun t => 5 * t, distinct_starts _ rfl _ fun a b h => Fin.ext (by simp at h; omega), by decide⟩

/-- Both tasks must run in `[0, 1]`, so both start at `0` on the one processor. -/
private theorem crowded :
    ¬ MultipleChoiceSchedulingWithinIntervalsFeasible (one [[(0, 1)], [(0, 1)]]) := by
  rintro ⟨s, hm, hI⟩
  have h0 : s ⟨0, by decide⟩ = 0 := by
    obtain ⟨I, hI', h1, h2⟩ := hI ⟨0, by decide⟩
    simp at hI'; subst hI'; change s _ + 1 ≤ 1 at h2; omega
  have h1 : s ⟨1, by decide⟩ = 0 := by
    obtain ⟨I, hI', h1, h2⟩ := hI ⟨1, by decide⟩
    simp at hI'; subst hI'; change s _ + 1 ≤ 1 at h2; omega
  have := hm 0
  have hf : (Finset.univ.filter fun t => s t ≤ 0 ∧ 0 < s t + (one [[(0, 1)], [(0, 1)]]).2.1) =
      Finset.univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases t
    · rw [show s _ = 0 from h0]; decide
    · rw [show s _ = 0 from h1]; decide
  rw [hf] at this
  exact absurd this (by decide)

/-- The decision problem accepts both feasible instances. -/
example : multipleChoiceSchedulingWithinIntervalsDec (bitEncode (one [[(0, 1)], [(0, 2)]])) =
      true ∧
    multipleChoiceSchedulingWithinIntervalsDec (bitEncode (one [[(0, 1)], [(0, 1), (5, 6)]])) =
      true := by
  have hw : WellFormed (one [[(0, 1)], [(0, 2)]]) := by unfold WellFormed; decide
  have hw' : WellFormed (one [[(0, 1)], [(0, 1), (5, 6)]]) := by unfold WellFormed; decide
  exact ⟨by simp [multipleChoiceSchedulingWithinIntervalsDec, bitDecode_bitEncode, hw, staggered],
    by simp [multipleChoiceSchedulingWithinIntervalsDec, bitDecode_bitEncode, hw', second_choice]⟩

/-- It rejects the encoding of the well-formed instance with both tasks in `[0, 1]`. -/
example : WellFormed (one [[(0, 1)], [(0, 1)]]) ∧
    multipleChoiceSchedulingWithinIntervalsDec (bitEncode (one [[(0, 1)], [(0, 1)]])) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [multipleChoiceSchedulingWithinIntervalsDec, bitDecode_bitEncode, crowded]

/-- Malformed: an interval `[0, 0]` too short for a unit task, though the task can use its other
interval `[0, 1]`. -/
example : MultipleChoiceSchedulingWithinIntervalsFeasible (one [[(0, 0), (0, 1)]]) ∧
    ¬ WellFormed (one [[(0, 0), (0, 1)]]) :=
  ⟨⟨fun _ => 0, distinct_starts _ rfl _ fun a b _ => Subsingleton.elim (α := Fin 1) a b, by decide⟩,
    by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipleChoiceSchedulingWithinIntervalsDec [true] = false := by
  have h : bitDecode (α := MultipleChoiceSchedulingWithinIntervalsInstance) [true] = none := rfl
  simp [multipleChoiceSchedulingWithinIntervalsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals
