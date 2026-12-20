/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Sipser

/-! # Tests for the balanced Sipser formula and circuit levels -/

namespace Cslib.Complexity.Sipser

open Circuits Classes

-- There are no middle gates at depth two. Each additional level contributes one copy of w.
example (m : ℕ) : ∃ a, fanIns m 2 = [a, m] := ⟨_, rfl⟩

example (m r : ℕ) :
    let w := ⌊(m : ℝ) * 2 ^ m / Real.logb 2 (Real.exp 1)⌋₊
    ∃ a, (fanIns m (r + 2)).prod = a * (w ^ r * m) ∧ (fanIns m (r + 2)).length = r + 2 := by
  simp [fanIns, List.prod_replicate]

-- Check every assignment, including which inputs belong to the same bottom gate.
example : ∀ a b c d : Bool, eval [2, 2] ![a, b, c, d] = ((a && b) || (c && d)) := by decide

example : ∀ a b c d : Bool, eval [2, 2, 1] ![a, b, c, d] = ((a || b) && (c || d)) := by decide

-- Empty fan-ins use the identities of the respective gates.
example : eval [0] Fin.elim0 = true ∧ eval [0, 2] Fin.elim0 = false := by decide

private abbrev twoLayers : Circuit acSignature 2 1 :=
  ⟨.gate (.gate .empty ⟨.and 2, fun i => .input i⟩) ⟨.or 1, fun _ => .gate 0⟩, fun _ => .gate 1⟩

-- The output is the last gate, at level zero; its argument is the gate at level one.
example : twoLayers.depth = 2 := rfl
example : twoLayers.GateAtLevel 0 1 := .refl _
example : twoLayers.GateAtLevel 1 0 :=
  Relation.RelatesInSteps.single ⟨1, rfl, (0 : Fin 1), rfl⟩
example : ¬twoLayers.GateAtLevel 0 0 := by
  rw [Circuit.GateAtLevel, Relation.RelatesInSteps.zero_iff]
  decide

end Cslib.Complexity.Sipser
