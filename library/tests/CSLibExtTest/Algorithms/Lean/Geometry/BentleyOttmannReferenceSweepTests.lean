/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmannReferenceSweep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the correctness of the Bentley–Ottmann reference sweep

Three real segments in general position cross pairwise at `(2, 2)`, `(7 / 2, 7 / 2)` and
`(5, 2)`; the third one is given right endpoint first. The theorem
`bentleyOttmann_referenceSweep` alone fixes the reports of the reference sweep, in this order,
the nine extracted events and the bound of twelve live slots. The exact-rational version of this
input is run in `BentleyOttmannTests`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

open AnySegments

private def threeReal (i : Fin 3) : (ℝ × ℝ) × (ℝ × ℝ) :=
  if i = 0 then ((0, 0), (8, 8)) else if i = 1 then ((1, 6), (7, 0)) else ((9, 2), (-1, 2))

private theorem fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem mem_rising {z : ℝ × ℝ} :
    z ∈ segment ℝ (threeReal 0).1 (threeReal 0).2 ↔ 0 ≤ z.1 ∧ z.1 ≤ 8 ∧ z.2 = z.1 := by
  have h (x : ℝ) : lineY (0, 0) (8, 8) x = x := by unfold lineY; ring
  have hs : threeReal 0 = ((0, 0), (8, 8)) := rfl
  rw [hs]
  simpa only [h] using
    (mem_segment_iff_lineY (p := (0, 0)) (q := (8, 8)) (z := z) (by norm_num : (0 : ℝ) < 8))

private theorem mem_falling {z : ℝ × ℝ} :
    z ∈ segment ℝ (threeReal 1).1 (threeReal 1).2 ↔ 1 ≤ z.1 ∧ z.1 ≤ 7 ∧ z.2 = 7 - z.1 := by
  have h (x : ℝ) : lineY (1, 6) (7, 0) x = 7 - x := by unfold lineY; ring
  have hs : threeReal 1 = ((1, 6), (7, 0)) := rfl
  rw [hs]
  simpa only [h] using
    (mem_segment_iff_lineY (p := (1, 6)) (q := (7, 0)) (z := z) (by norm_num : (1 : ℝ) < 7))

private theorem mem_flat {z : ℝ × ℝ} :
    z ∈ segment ℝ (threeReal 2).1 (threeReal 2).2 ↔ -1 ≤ z.1 ∧ z.1 ≤ 9 ∧ z.2 = 2 := by
  have h (x : ℝ) : lineY (-1, 2) (9, 2) x = 2 := by unfold lineY; ring
  have hs : threeReal 2 = ((9, 2), (-1, 2)) := rfl
  rw [hs, segment_symm]
  simpa only [h] using
    (mem_segment_iff_lineY (p := (-1, 2)) (q := (9, 2)) (z := z) (by norm_num : (-1 : ℝ) < 9))

private theorem mem_seg_iff (i : Fin 3) {z : ℝ × ℝ} :
    z ∈ segment ℝ (threeReal i).1 (threeReal i).2 ↔
      (i = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ 8 ∧ z.2 = z.1) ∨ (i = 1 ∧ 1 ≤ z.1 ∧ z.1 ≤ 7 ∧ z.2 = 7 - z.1) ∨
        (i = 2 ∧ -1 ≤ z.1 ∧ z.1 ≤ 9 ∧ z.2 = 2) := by
  rcases fin_three i with rfl | rfl | rfl
  · simp [mem_rising]
  · simp [mem_falling]
  · simp [mem_flat]

/-- The points common to two distinct segments of the input. -/
private theorem crossed_iff (p : ℝ × ℝ) :
    (∃ i j, i ≠ j ∧
        p ∈ segment ℝ (threeReal i).1 (threeReal i).2 ∩ segment ℝ (threeReal j).1 (threeReal j).2) ↔
      p = (2, 2) ∨ p = (7 / 2, 7 / 2) ∨ p = (5, 2) := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    rw [mem_seg_iff] at hi hj
    rcases hi with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
      rcases hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    all_goals first
      | exact absurd rfl hij
      | exact Or.inl (Prod.ext (by linarith) (by linarith))
      | exact Or.inr (Or.inl (Prod.ext (by linarith) (by linarith)))
      | exact Or.inr (Or.inr (Prod.ext (by linarith) (by linarith)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 2, by decide, mem_rising.mpr (by norm_num), mem_flat.mpr (by norm_num)⟩
    · exact ⟨0, 1, by decide, mem_rising.mpr (by norm_num), mem_falling.mpr (by norm_num)⟩
    · exact ⟨1, 2, by decide, mem_falling.mpr (by norm_num), mem_flat.mpr (by norm_num)⟩

private theorem threeReal_events {z : ℝ × ℝ} (hz : z ∈ segmentSweepEvents threeReal) :
    z = (0, 0) ∨ z = (8, 8) ∨ z = (1, 6) ∨ z = (7, 0) ∨ z = (9, 2) ∨ z = (-1, 2) ∨
      z = (2, 2) ∨ z = (7 / 2, 7 / 2) ∨ z = (5, 2) := by
  rcases mem_segmentSweepEvents_iff.mp hz with ⟨i, hi | hi⟩ | hc
  · rcases fin_three i with rfl | rfl | rfl <;> simp [hi, threeReal]
  · rcases fin_three i with rfl | rfl | rfl <;> simp [hi, threeReal]
  · rcases (crossed_iff z).mp hc with h | h | h <;> simp [h]

/-- The input is in general position: it satisfies the hypothesis of the theorem. -/
private theorem threeReal_generalPosition : GeneralPosition threeReal where
  nonvertical i := by rcases fin_three i with rfl | rfl | rfl <;> norm_num [threeReal]
  endpoints {i j} hij := by
    rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | (simp only [mem_seg_iff]; norm_num [threeReal])
  noTriple {i j k} hij hjk hik := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun p ⟨⟨hi, hj⟩, hk⟩ => ?_
    rw [mem_seg_iff] at hi hj hk
    rcases hi with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
      rcases hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
      rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    all_goals first
      | exact absurd rfl hij
      | exact absurd rfl hjk
      | exact absurd rfl hik
      | linarith
  distinctEventX := by
    intro p hp q hq hx
    rcases threeReal_events hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases threeReal_events hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | norm_num at hx

/-- A list sorted by strictly increasing abscissa whose members are the three crossings is their
list in abscissa order. -/
private theorem eq_of_sorted_of_mem_iff {l : List (ℝ × ℝ)}
    (hl : l.Pairwise fun p q => p.1 < q.1)
    (hmem : ∀ p, p ∈ l ↔ p = (2, 2) ∨ p = (7 / 2, 7 / 2) ∨ p = (5, 2)) :
    l = [(2, 2), (7 / 2, 7 / 2), (5, 2)] := by
  have hsorted : [((2, 2) : ℝ × ℝ), (7 / 2, 7 / 2), (5, 2)].Pairwise fun p q => p.1 < q.1 := by
    norm_num
  have nodup {l' : List (ℝ × ℝ)} (h : l'.Pairwise fun p q => p.1 < q.1) : l'.Nodup :=
    h.imp fun hpq he => by subst he; exact lt_irrefl _ hpq
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _))
    hl hsorted ((List.perm_ext_iff_of_nodup (nodup hl) (nodup hsorted)).mpr fun p => ?_)
  rw [hmem]
  simp

/-- The theorem fixes the reports: the three crossings, each once, by increasing abscissa. -/
example : reports threeReal = some [(2, 2), (7 / 2, 7 / 2), (5, 2)] := by
  obtain ⟨-, events, edits, points, -, hreports, -, -, hsorted, hmem⟩ :=
    bentleyOttmann_referenceSweep threeReal threeReal_generalPosition
  rw [hreports, eq_of_sorted_of_mem_iff hsorted fun p => (hmem p).trans (crossed_iff p)]

/-- The run extracts the six endpoint events and the three crossing events. -/
example : ∃ events edits, Execution threeReal initial events edits ∧ events.length = 9 := by
  obtain ⟨-, events, edits, points, hexec, -, -, hlength, hsorted, hmem⟩ :=
    bentleyOttmann_referenceSweep threeReal threeReal_generalPosition
  refine ⟨events, edits, hexec, ?_⟩
  rw [hlength, eq_of_sorted_of_mem_iff hsorted fun p => (hmem p).trans (crossed_iff p)]
  rfl

/-- The crossing events of the run are the reports. The theorem's `fun | ...` and the one here are
distinct auxiliary matchers, equal on each event. -/
example : ∃ events edits, Execution threeReal initial events edits ∧
    (events.filterMap fun
      | .crossing _ z => some z
      | _ => none) = [(2, 2), (7 / 2, 7 / 2), (5, 2)] := by
  obtain ⟨-, events, edits, points, hexec, -, hcrossings, -, hsorted, hmem⟩ :=
    bentleyOttmann_referenceSweep threeReal threeReal_generalPosition
  refine ⟨events, edits, hexec, ?_⟩
  rw [← eq_of_sorted_of_mem_iff hsorted fun p => (hmem p).trans (crossed_iff p), ← hcrossings]
  exact List.filterMap_congr rfl fun e _ => by cases e <;> rfl

/-- Every reachable state of the run uses at most `4 * 3` status and queue slots. -/
example (s : State ℝ 3) (hs : Reachable threeReal s) : s.status.length + s.queue.length ≤ 12 :=
  (bentleyOttmann_referenceSweep threeReal threeReal_generalPosition).1 s hs

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
