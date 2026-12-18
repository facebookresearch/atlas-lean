/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmann
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
meta import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmann
meta import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests of the Bentley–Ottmann sweep

Run exact-rational fixtures of the queue updates and the output stream. The closed evaluations
are executed tests, not assertions installed as axioms in the library.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

private meta def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private meta def interruption : Fin 3 → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((0, 0), (10, 10))
  | 1 => ((9, 0), (1, 8))
  | _ => ((2, 4), (3, 4))

private meta def stateAfter (k : ℕ) : Option (State ℚ 3) :=
  (List.range k).foldl (fun s _ => s.bind fun t => (step interruption t).map Prod.fst)
    (some initial)

private meta def crossingAB : Event ℚ 3 := .crossing (0, 1) (9 / 2, 9 / 2)

#eval check "schedule first adjacent crossing" <|
  decide ((stateAfter 2).map (fun s => s.queue.contains crossingAB) = some true)

-- The horizontal segment starts between the other two, then leaves before they cross.
#eval check "cancel broken adjacency" <|
  decide ((stateAfter 3).map (fun s => (s.status, s.queue.contains crossingAB)) =
    some ([0, 2, 1], false))

#eval check "reschedule after finish" <|
  decide ((stateAfter 4).map (fun s => (s.status, s.queue.contains crossingAB)) =
    some ([0, 1], true))

#eval check "swap the two segments without requeuing their crossing" <|
  decide ((stateAfter 5).map (fun s => (s.status, s.queue.contains crossingAB)) =
    some ([1, 0], false))

#eval check "rescheduled crossing is emitted exactly once" <|
  decide (reports interruption = some [(9 / 2, 9 / 2)])

private meta def threeCrossings : Fin 3 → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((0, 0), (8, 8))
  | 1 => ((1, 6), (7, 0))
  | _ => ((9, 2), (-1, 2))

-- All three crossings are discovered dynamically; reports arrive in abscissa order.
#eval check "three dynamically discovered crossings" <|
  decide (reports threeCrossings = some [(2, 2), (7 / 2, 7 / 2), (5, 2)])

#eval check "stream reports to a count without retaining the points" <|
  decide (sweep threeCrossings (fun count _ => count + 1) (0 : ℕ) = some 3)

#eval check "never schedule the current abscissa" <|
  decide (schedule threeCrossings (7 / 2) (0, 1) = none)

#eval check "never schedule behind the sweep" <|
  decide (schedule threeCrossings 4 (0, 1) = none)

#eval check "reject a crossing event for nonconsecutive segments" <|
  decide (statusPatch threeCrossings [0, 2, 1] (.crossing (0, 1) (7 / 2, 7 / 2)) = none)

#eval check "parallel segments do not cross" <|
  decide (crossingPoint (n := 2) (K := ℚ)
    (fun i => if i = 0 then ((0, 0), (4, 0)) else ((1, 1), (3, 1))) 0 1 = none)

#eval check "an endpoint contact is not a proper crossing" <|
  decide (crossingPoint (n := 2) (K := ℚ)
    (fun i => if i = 0 then ((0, 0), (4, 0)) else ((1, 0), (3, 1))) 0 1 = none)

#eval check "the empty sweep terminates with zero fuel" <|
  decide (sweep (n := 0) (K := ℚ) (fun i => Fin.elim0 i) (fun count _ => count + 1)
    (0 : ℕ) = some 0)

example (S : Fin 4 → (ℝ × ℝ) × (ℝ × ℝ)) {zs : List (ℝ × ℝ)} (h : reports S = some zs)
    {z : ℝ × ℝ} (hz : z ∈ zs) :
    ∃ i j, i ≠ j ∧ z ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2 :=
  reports_sound S h z hz

example (state : State ℝ 3) (hn : state.status.Nodup)
    (he : (pendingEndpoints state.queue).length ≤ 6)
    (hk : (state.queue.filterMap Event.crossingKey).Nodup)
    (hs : state.queue.filterMap Event.crossingKey ⊆ adjacentKeys state.status) :
    state.status.length + state.queue.length ≤ 12 :=
  live_slots_le state hn he hk hs

/-! ## General-position controls over the reals -/

open AnySegments

private theorem zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

-- Any triple of indices in a two-segment input repeats an index.
private theorem noTriple_pair (S : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ)) {i j k : Fin 2}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2 ∩
      segment ℝ (S k).1 (S k).2 = ∅ := by
  rcases zero_or_one i with rfl | rfl <;> rcases zero_or_one j with rfl | rfl <;>
    rcases zero_or_one k with rfl | rfl <;> contradiction

-- The real version of the proper-crossing fixture used by the execution tests.
private def realCrossing (i : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) :=
  if i = 0 then ((0, 0), (4, 4)) else ((1, 3), (3, 1))

private theorem on_rising {z : ℝ × ℝ} :
    z ∈ segment ℝ (0, 0) (4, 4) ↔ 0 ≤ z.1 ∧ z.1 ≤ 4 ∧ z.2 = z.1 := by
  have h (x : ℝ) : lineY (0, 0) (4, 4) x = x := by unfold lineY; ring
  simpa only [h] using (mem_segment_iff_lineY (p := (0, 0)) (q := (4, 4)) (z := z)
    (by norm_num : (0 : ℝ) < 4))

private theorem on_falling {z : ℝ × ℝ} :
    z ∈ segment ℝ (1, 3) (3, 1) ↔ 1 ≤ z.1 ∧ z.1 ≤ 3 ∧ z.2 = 4 - z.1 := by
  have h (x : ℝ) : lineY (1, 3) (3, 1) x = 4 - x := by unfold lineY; ring
  simpa only [h] using (mem_segment_iff_lineY (p := (1, 3)) (q := (3, 1)) (z := z)
    (by norm_num : (1 : ℝ) < 3))

private theorem crossing_eq {z : ℝ × ℝ} (h₀ : z ∈ segment ℝ (0, 0) (4, 4))
    (h₁ : z ∈ segment ℝ (1, 3) (3, 1)) : z = (2, 2) := by
  have h := (on_rising.mp h₀).2.2
  have h' := (on_falling.mp h₁).2.2
  exact Prod.ext (by linarith : z.1 = 2) (by linarith : z.2 = 2)

private theorem realCrossing_event_cases {z : ℝ × ℝ} (hz : z ∈ segmentSweepEvents realCrossing) :
    z = (0, 0) ∨ z = (1, 3) ∨ z = (2, 2) ∨ z = (3, 1) ∨ z = (4, 4) := by
  rcases mem_segmentSweepEvents_iff.mp hz with ⟨i, hi | hi⟩ | ⟨i, j, hij, hi, hj⟩
  · rcases zero_or_one i with rfl | rfl
    · exact Or.inl (by simpa [realCrossing] using hi)
    · exact Or.inr (Or.inl (by simpa [realCrossing] using hi))
  · rcases zero_or_one i with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [realCrossing] using hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [realCrossing] using hi))))
  · refine Or.inr (Or.inr (Or.inl ?_))
    rcases zero_or_one i with rfl | rfl <;> rcases zero_or_one j with rfl | rfl
    · contradiction
    · exact crossing_eq (by simpa [realCrossing] using hi) (by simpa [realCrossing] using hj)
    · exact crossing_eq (by simpa [realCrossing] using hj) (by simpa [realCrossing] using hi)
    · contradiction

-- An actual proper crossing is an event, not just an element of the list of possible points.
example : ((2, 2) : ℝ × ℝ) ∈ segmentSweepEvents realCrossing := by
  refine mem_segmentSweepEvents_iff.mpr (Or.inr ⟨0, 1, by decide, ?_, ?_⟩)
  · have h : ((2, 2) : ℝ × ℝ) ∈ segment ℝ (0, 0) (4, 4) := on_rising.mpr (by norm_num)
    simpa [realCrossing] using h
  · have h : ((2, 2) : ℝ × ℝ) ∈ segment ℝ (1, 3) (3, 1) := on_falling.mpr (by norm_num)
    simpa [realCrossing] using h

example : GeneralPosition realCrossing where
  nonvertical i := by rcases zero_or_one i with rfl | rfl <;> norm_num [realCrossing]
  endpoints {i j} hij := by
    rcases zero_or_one i with rfl | rfl <;> rcases zero_or_one j with rfl | rfl
    · contradiction
    · norm_num [realCrossing, on_falling]
    · norm_num [realCrossing, on_rising]
    · contradiction
  noTriple {i j k} hij hjk hik := noTriple_pair realCrossing (i := i) (j := j) (k := k) hij hjk hik
  distinctEventX := by
    intro p hp q hq hx
    rcases realCrossing_event_cases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases realCrossing_event_cases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | norm_num at hx

private def sharedAbscissa (i : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) :=
  if i = 0 then ((0, 0), (4, 0)) else ((0, 1), (3, 1))

private theorem sharedAbscissa_height (i : Fin 2) {z : ℝ × ℝ}
    (h : z ∈ segment ℝ (sharedAbscissa i).1 (sharedAbscissa i).2) : z.2 = (sharedAbscissa i).1.2 := by
  have hv : (sharedAbscissa i).1.1 < (sharedAbscissa i).2.1 := by
    rcases zero_or_one i with rfl | rfl <;> norm_num [sharedAbscissa]
  have h' := ((mem_segment_iff_lineY (z := z) hv).mp h).2.2
  rcases zero_or_one i with rfl | rfl <;> simpa [sharedAbscissa, lineY] using h'

-- These two segments are nonvertical and disjoint: no endpoint contact or triple intersection
-- explains the rejection. Only the two distinct starts sharing x = 0 make the input invalid.
example :
    (∀ i, (sharedAbscissa i).1.1 ≠ (sharedAbscissa i).2.1) ∧
    (∀ ⦃i j⦄, i ≠ j → (sharedAbscissa i).1 ∉ segment ℝ (sharedAbscissa j).1 (sharedAbscissa j).2 ∧
      (sharedAbscissa i).2 ∉ segment ℝ (sharedAbscissa j).1 (sharedAbscissa j).2) ∧
    Disjoint (segment ℝ (sharedAbscissa 0).1 (sharedAbscissa 0).2)
      (segment ℝ (sharedAbscissa 1).1 (sharedAbscissa 1).2) ∧
    ¬ GeneralPosition sharedAbscissa := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rcases zero_or_one i with rfl | rfl <;> norm_num [sharedAbscissa]
  · intro i j hij
    rcases zero_or_one i with rfl | rfl <;> rcases zero_or_one j with rfl | rfl
    · contradiction
    · constructor <;> intro h <;> have hh := sharedAbscissa_height 1 h <;>
        norm_num [sharedAbscissa] at hh
    · constructor <;> intro h <;> have hh := sharedAbscissa_height 0 h <;>
        norm_num [sharedAbscissa] at hh
    · contradiction
  · rw [Set.disjoint_left]
    intro p hp hq
    have h := (sharedAbscissa_height 0 hp).symm.trans (sharedAbscissa_height 1 hq)
    norm_num [sharedAbscissa] at h
  · intro h
    have ha : (sharedAbscissa 0).1 ∈ segmentSweepEvents sharedAbscissa :=
      mem_segmentSweepEvents_iff.mpr (Or.inl ⟨0, Or.inl rfl⟩)
    have hb : (sharedAbscissa 1).1 ∈ segmentSweepEvents sharedAbscissa :=
      mem_segmentSweepEvents_iff.mpr (Or.inl ⟨1, Or.inl rfl⟩)
    have hx : (sharedAbscissa 0).1.1 = (sharedAbscissa 1).1.1 := by norm_num [sharedAbscissa]
    have hy := congrArg Prod.snd (h.distinctEventX ha hb hx)
    norm_num [sharedAbscissa] at hy

/-! ## Execution-model controls -/

private def twoSegments : Fin 2 → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((0, 0), (4, 4))
  | _ => ((1, 3), (3, 1))

section

variable {n : ℕ} (S : Fin n → (ℚ × ℚ) × (ℚ × ℚ))

/-- Observe the extracted events and both lists of edits from the actual event transitions. -/
private def trace : ℕ → State ℚ n → Option (List (Event ℚ n) × ℕ)
  | 0, s => if s.queue = [] then some ([], 0) else none
  | fuel + 1, s =>
    if s.queue = [] then some ([], 0)
    else
      match extractNext S s.queue with
      | none => none
      | some (e, rest) =>
        match statusPatch S s.status e with
        | none => none
        | some p => (trace fuel ⟨p.status, updateQueue S (eventX S e) p rest⟩).map
            fun result => (e :: result.1, result.2 + p.removed.length + p.added.length)

private theorem execution_of_trace : ∀ (fuel : ℕ) (s : State ℚ n) (es : List (Event ℚ n)) (k : ℕ),
    trace S fuel s = some (es, k) → Execution S s es k := by
  intro fuel
  induction fuel with
  | zero =>
    intro s es k h
    unfold trace at h
    split at h
    · next hq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact .done hq
    · contradiction
  | succ fuel ih =>
    intro s es k h
    unfold trace at h
    split at h
    · next hq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact .done hq
    · split at h
      · contradiction
      · next e rest hex =>
        split at h
        · contradiction
        · next p hp =>
          cases hr : trace S fuel ⟨p.status, updateQueue S (eventX S e) p rest⟩ with
          | none => rw [hr] at h; contradiction
          | some result =>
            rw [hr] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
            exact .next hex hp (ih _ _ _ hr)

/-- The state after a specified number of successful reference steps. -/
private def iterateState : ℕ → State ℚ n → Option (State ℚ n)
  | 0, s => some s
  | fuel + 1, s => (step S s).bind fun r => iterateState fuel r.1

private theorem reachable_of_iterateState : ∀ (fuel : ℕ) (s t : State ℚ n), Reachable S s →
    iterateState S fuel s = some t → Reachable S t := by
  intro fuel
  induction fuel with
  | zero => intro s t hs h; cases h; exact hs
  | succ fuel ih =>
    intro s t hs h
    unfold iterateState at h
    cases hst : step S s with
    | none => rw [hst] at h; contradiction
    | some r =>
      rw [hst] at h
      exact ih r.1 t (.next hs hst) h

end

-- The five actual events create one adjacency at the second start and break it at a finish.
example : ∃ es, Execution twoSegments initial es 2 ∧ es.length = 5 := by
  have h : trace twoSegments 5 initial =
      some ([.start 0, .start 1, .crossing (0, 1) (2, 2), .finish 1, .finish 0], 2) := by
    decide +kernel
  exact ⟨_, execution_of_trace twoSegments 5 initial _ 2 h, rfl⟩

-- A step that reports a crossing still contributes its post-swap state to the space invariant.
example : Reachable twoSegments ⟨[1, 0], [.finish 0, .finish 1]⟩ :=
  reachable_of_iterateState twoSegments 3 initial _ .initial (by decide +kernel)

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
