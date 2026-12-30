/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Switches

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Switch

open ExactCoverBy3Sets

/-- The two copies share one backbone cycle and three element cycles. -/
private abbrev copies := [[0, 1, 2], [0, 1, 2]]

/-- The next occurrence of the first element lies in the other triple. -/
example : wire copies (0, 1) = (1, 1) := by decide

/-- One switch suffices, even though both occurrences have the same triple value. -/
example : ∃ s : Finset (Fin copies.length), s.card ≤ 1 ∧ Single copies s := by
  have hw : WellFormed (1, copies) := by unfold WellFormed copies; decide
  apply ((feasible_iff hw).mp _).2
  refine ⟨copies, List.Sublist.refl _, fun x hx => ?_⟩
  have hm : x ∈ [0, 1, 2] := by simp; omega
  exact ⟨_, ⟨by simp [copies], hm⟩, fun a h => by simpa [copies] using h.1⟩

/-- A missing element is rejected even if the remaining switches form a circuit. -/
example : ¬ExactCoverBy3SetsFeasible (2, copies) := by
  have hw : WellFormed (2, copies) := by unfold WellFormed copies; decide
  intro h
  have := ((feasible_iff hw).mp h).1 3 (by decide)
  simp [copies] at this

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Switch
