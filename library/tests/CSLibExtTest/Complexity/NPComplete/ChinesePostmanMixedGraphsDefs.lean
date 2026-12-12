/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ChinesePostmanMixedGraphsInstance) :
    chinesePostmanMixedGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ ChinesePostmanMixedGraphsFeasible i := by
  simp [chinesePostmanMixedGraphsDec, bitDecode_bitEncode]

/-- A directed edge `0 → 1` and an undirected edge `{0, 1}`, both of length `1`; bound `B`. -/
private abbrev mixed (B : ℕ) : ChinesePostmanMixedGraphsInstance :=
  (2, [(0, 1, 1)], [(0, 1, 1)], B)

/-- The directed edge `0 → 1` alone; bound `B`. -/
private abbrev oneWay (B : ℕ) : ChinesePostmanMixedGraphsInstance := (2, [(0, 1, 1)], [], B)

/-- `stepEnds` reads a directed edge in its direction and an undirected edge in the chosen
orientation; a missing edge reads as `(0, 0, 0)`. -/
example : stepEnds (mixed 2) (true, 0, false) = (0, 1) ∧
    stepEnds (mixed 2) (false, 0, true) = (0, 1) ∧
    stepEnds (mixed 2) (false, 0, false) = (1, 0) ∧
    stepEnds (mixed 2) (true, 5, true) = (0, 0) ∧ stepLength (mixed 2) (false, 0, true) = 1 := by
  decide

/-- The mixed instance is well formed for a positive bound. -/
private theorem mixed_wellFormed (B : ℕ) (hB : 0 < B) : WellFormed (mixed B) :=
  ⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    hB⟩

/-- Along the directed edge, then back along the undirected edge: length `2`. -/
private theorem mixed_feasible : ChinesePostmanMixedGraphsFeasible (mixed 2) :=
  ⟨[(true, 0, false), (false, 0, false)], by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- An undirected edge may be traversed in both orientations: back and forth costs `2`. -/
example : ChinesePostmanMixedGraphsFeasible (2, [], [(0, 1, 1)], 2) :=
  ⟨[(false, 0, true), (false, 0, false)], by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- Every step of a walk of `oneWay B` runs along the one directed edge, from `0` to `1`. -/
private theorem oneWay_ends (B : ℕ) (u : Step)
    (h : u.2.1 < if u.1 then (oneWay B).2.1.length else (oneWay B).2.2.1.length) :
    stepEnds (oneWay B) u = (0, 1) := by
  obtain ⟨b, j, o⟩ := u
  cases b
  · simp at h
  · simp at h
    subst h
    rfl

/-- The directed edge alone admits no closed walk: every step ends at `1` and starts at `0`. -/
private theorem oneWay_infeasible : ¬ ChinesePostmanMixedGraphsFeasible (oneWay 9) := by
  rintro ⟨walk, hidx, -, hclosed, hdir, -, -⟩
  obtain ⟨s, hs, -, -⟩ := hdir 0 (by decide)
  rcases walk with _ | ⟨a, rest⟩
  · simp at hs
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hclosed
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hclosed
  rw [oneWay_ends 9 _ (hidx _ (List.getLast_mem _)), oneWay_ends 9 a (hidx a (by simp))]
    at hclosed
  simp at hclosed

/-- The decision problem accepts the mixed instance with bound `2`. -/
example : chinesePostmanMixedGraphsDec (bitEncode (mixed 2)) = true := by
  simp [chinesePostmanMixedGraphsDec, bitDecode_bitEncode, mixed_wellFormed 2 (by decide),
    mixed_feasible]

/-- It rejects the well-formed one-way instance: the edge's direction binds. -/
example : WellFormed (oneWay 9) ∧ chinesePostmanMixedGraphsDec (bitEncode (oneWay 9)) = false :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by
    simp [chinesePostmanMixedGraphsDec, bitDecode_bitEncode, oneWay_infeasible]⟩

/-- Malformed but feasible: with no edges the empty walk meets the bound `0`, which is not
positive; the decision problem rejects the instance only through `WellFormed`. -/
example : ChinesePostmanMixedGraphsFeasible (1, [], [], 0) ∧
    chinesePostmanMixedGraphsDec
      (bitEncode ((1, [], [], 0) : ChinesePostmanMixedGraphsInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [], 0) : ChinesePostmanMixedGraphsInstance) :=
    fun h => absurd h.2.2.2.2 (by decide)
  exact ⟨⟨[], by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by simp [chinesePostmanMixedGraphsDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a directed loop, a repeated directed edge, or an undirected edge listed in both
orientations. -/
example : ¬ WellFormed ((2, [(0, 0, 1)], [], 1) : ChinesePostmanMixedGraphsInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 1), (0, 1, 2)], [], 1) : ChinesePostmanMixedGraphsInstance) ∧
    ¬ WellFormed ((2, [], [(0, 1, 1), (1, 0, 1)], 1) : ChinesePostmanMixedGraphsInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold WellFormed <;> decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chinesePostmanMixedGraphsDec [true] = false := by
  have h : bitDecode (α := ChinesePostmanMixedGraphsInstance) [true] = none := rfl
  simp [chinesePostmanMixedGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs
