/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KStackerCraneDefs

namespace MetaMathlibExt.Complexity.NPComplete.KStackerCrane

open StackerCrane (StackerCraneInstance moves)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The arc `0 → 1` and the edge `1 - 0`, each of length `1`, bound `2`; one cycle from `0`. -/
private abbrev loop : KStackerCraneInstance := ((2, [(0, 1, 1)], [(1, 0, 1)], 2), 0, 1)

/-- The arc `0 → 1` alone, bound `5`: nothing leads back to `0`. -/
private abbrev oneWay : KStackerCraneInstance := ((2, [(0, 1, 1)], [], 5), 0, 1)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : KStackerCraneInstance) :
    kStackerCraneDec (bitEncode i) = true ↔ WellFormed i ∧ KStackerCraneFeasible i := by
  simp [kStackerCraneDec, bitDecode_bitEncode]

/-- The moves list the arcs, then the edges, then the edges reversed. -/
example : moves loop.1 = [(0, 1, 1), (1, 0, 1), (0, 1, 1)] := rfl

/-- Taking the arc and then the edge back is one cycle of length `2` from `0`. -/
private theorem loop_feasible : KStackerCraneFeasible loop := by
  let c : List (Fin (moves loop.1).length) := [⟨0, by decide⟩, ⟨1, by decide⟩]
  refine ⟨[c], rfl, fun c' hc => ?_, fun a ha => ⟨c, List.mem_singleton_self _, ?_⟩⟩
  · simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨by unfold IsCycleAt; decide, by decide⟩
  · have : (a : ℕ) = 0 := by simpa using ha
    simp [c, Fin.ext_iff, this]

/-- The decision problem accepts the arc with its return edge. -/
example : kStackerCraneDec (bitEncode loop) = true := by
  have hw : WellFormed loop := by unfold WellFormed StackerCrane.WellFormed; decide
  simp [kStackerCraneDec, bitDecode_bitEncode, hw, loop_feasible]

/-- The only move ends at `1` and starts at `0`. -/
private theorem oneWay_no_link : ∀ a b : Fin (moves oneWay.1).length,
    ((moves oneWay.1)[a]).2.1 ≠ ((moves oneWay.1)[b]).1 := by
  decide

/-- No move ends where a move starts, so no cycle covers the arc. -/
private theorem oneWay_infeasible : ¬ KStackerCraneFeasible oneWay := by
  rintro ⟨cs, -, hcyc, hcov⟩
  obtain ⟨c, hc, h0⟩ := hcov ⟨0, by decide⟩ (by decide)
  have hj := (hcyc c hc).1.1 0 (List.length_pos_of_mem h0)
  exact oneWay_no_link _ _ hj

/-- The decision problem rejects the well-formed one-way arc. -/
example : WellFormed oneWay ∧ kStackerCraneDec (bitEncode oneWay) = false := by
  refine ⟨by unfold WellFormed StackerCrane.WellFormed; decide, ?_⟩
  simp [kStackerCraneDec, bitDecode_bitEncode, oneWay_infeasible]

/-- With no arcs and no cycles asked for, the empty list of cycles is feasible on its own. -/
private theorem none_feasible :
    KStackerCraneFeasible (((2, [], [], 1), 0, 0) : KStackerCraneInstance) :=
  ⟨[], rfl, by simp, fun a ha => absurd ha (by simp)⟩

/-- Well-formedness asks for at least one cycle, so the decision problem rejects it. -/
example : ¬ WellFormed (((2, [], [], 1), 0, 0) : KStackerCraneInstance) ∧
    kStackerCraneDec (bitEncode (((2, [], [], 1), 0, 0) : KStackerCraneInstance)) = false := by
  have hw : ¬ WellFormed (((2, [], [], 1), 0, 0) : KStackerCraneInstance) := by
    unfold WellFormed StackerCrane.WellFormed; decide
  exact ⟨hw, by simp [kStackerCraneDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a start vertex out of range. -/
example : ¬ WellFormed (((2, [(0, 1, 1)], [(1, 0, 1)], 2), 2, 1) : KStackerCraneInstance) := by
  unfold WellFormed StackerCrane.WellFormed; decide

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed
    (((2, [(0, 1, 1)], [(1, 0, 1), (0, 1, 1)], 2), 0, 1) : KStackerCraneInstance) := by
  unfold WellFormed StackerCrane.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : kStackerCraneDec [true] = false := by
  have h : bitDecode (α := KStackerCraneInstance) [true] = none := rfl
  simp [kStackerCraneDec, h]

end MetaMathlibExt.Complexity.NPComplete.KStackerCrane
