/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardinessCertificate
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

open BitstringEncoding

-- The second job has an empty setup inside the first job's setup, on another machine.
example : ∃ u : Fin 2 → ℕ,
    IsSingleServerSchedule 2 (fun j => if j = 0 then 4 else 0) (fun _ => 1) id u ∧
      ∀ j, u j ≤ 6 := by
  have h : IsSingleServerSchedule 2 (fun j : Fin 2 => if j = 0 then 4 else 0)
      (fun _ => 1) id (fun j => 50 + j.val) := by
    unfold IsSingleServerSchedule
    decide
  obtain ⟨u, hu, -, hb⟩ := h.compact
  exact ⟨u, hu, fun j => (hb j).trans (by decide)⟩

-- A noncanonical payload for the bound, with no jobs.
example : ∃ μ : Fin 0 → Fin 2, ∃ t : Fin 0 → ℕ,
    (bitEncode (List.ofFn (fun j => (μ j).val), List.ofFn t)).length ≤ 31 := by
  have hx : bitDecode (α := TwoMachineSingleServerUnitInstance) [false, false] = some ([], 2) := rfl
  have hf : TwoMachineSingleServerUnitWeightedTardinessFeasible ([], 2) := by
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_⟩
    · unfold IsSingleServerSchedule
      decide
    · decide
  obtain ⟨μ, t, -, -, hb⟩ := exists_short_schedule hx hf
  exact ⟨μ, t, hb⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness
