/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.Peripheral.PollingDeadline
import Mathlib.Tactic.NormNum

/-! # Deadline and boundary tests for the sampled register -/

namespace Cslib.Semantics.Peripheral.PollingTrace

open OverwriteSampleRegister

-- Equal values from distinct publications, with one stall cycle on each side of each poll.
private noncomputable def spaced : PollingTrace Bool where
  event
    | 0 => some (.publish 1 true)
    | 2 => some (.read (some (1, true)))
    | 3 => some (.publish 2 true)
    | 5 => some (.read (some (2, true)))
    | _ => none
  slot
    | 1 | 2 => some (1, true)
    | 4 | 5 => some (2, true)
    | _ => none
  time i := i
  ordered := Nat.mono_cast
  initial := rfl
  step := by
    rintro (_ | _ | _ | _ | _ | _ | i)
    · exact RegisterStep.publish _ _ _
    · rfl
    · exact RegisterStep.read _
    · exact RegisterStep.publish _ _ _
    · rfl
    · exact RegisterStep.read _
    · rfl

private theorem spaced_indices {i n : ℕ} {v : Bool}
    (h : spaced.event i = some (.publish n v)) : i = 0 ∨ i = 3 := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> first | decide | cases h

example : ∃ j > 3, spaced.time j - spaced.time 3 < 3 ∧
    spaced.event j = some (.read (some (2, true))) ∧ spaced.readsBefore j = [(1, true)] := by
  have hb : spaced.PollingBudget 2 1 1 1 1 := by
    intro i n v hi
    rcases spaced_indices hi with rfl | rfl
    · refine ⟨1, by decide, rfl, 1, by norm_num, by norm_num, ?_, fun _ =>
        ⟨2, by decide, ⟨some (1, true), rfl⟩, ?_⟩⟩ <;> norm_num [spaced]
    · refine ⟨4, by decide, rfl, 1, by norm_num, by norm_num, ?_, fun _ =>
        ⟨5, by decide, ⟨some (2, true), rfl⟩, ?_⟩⟩ <;> norm_num [spaced]
  have hsep : ∀ i j n v m w, i < j → spaced.event i = some (.publish n v) →
      spaced.event j = some (.publish m w) → (3 : ℝ) ≤ spaced.time j - spaced.time i := by
    intro i j n v m w hij hi hj
    rcases spaced_indices hi with rfl | rfl <;> rcases spaced_indices hj with rfl | rfl <;>
      first | omega | norm_num [spaced]
  exact ((spaced.polling_deadline (by norm_num) hsep hb (by norm_num)).1 3 2 true rfl).2

-- At equality the second publication can precede the read at the very same time.
private noncomputable def tied : PollingTrace Bool where
  event
    | 0 => some (.publish 1 false)
    | 2 => some (.publish 2 true)
    | 3 => some (.read (some (2, true)))
    | _ => none
  slot
    | 1 | 2 => some (1, false)
    | 3 => some (2, true)
    | _ => none
  time i := (min i 2 : ℕ)
  ordered := fun _ _ h => Nat.mono_cast (min_le_min_right 2 h)
  initial := rfl
  step := by
    rintro (_ | _ | _ | _ | i)
    · exact RegisterStep.publish _ _ _
    · rfl
    · exact RegisterStep.publish _ _ _
    · exact RegisterStep.read _
    · rfl

example : tied.PollingBudget 1 1 1 0 0 ∧ tied.time 2 - tied.time 0 = 2 ∧
    tied.slot 2 = some (1, false) ∧ tied.readsBefore 4 = [(2, true)] := by
  refine ⟨?_, by norm_num [tied], rfl, rfl⟩
  rintro (_ | _ | _ | _ | i) n v hi
  · refine ⟨1, by decide, rfl, 0, by norm_num, by norm_num, ?_, fun _ =>
      ⟨3, by decide, ⟨some (2, true), rfl⟩, ?_⟩⟩ <;> norm_num [tied]
  · cases hi
  · exact ⟨4, by decide, rfl, 0, by norm_num, by norm_num, by norm_num [tied],
      fun h => by cases h⟩
  · cases hi
  · cases hi

end Cslib.Semantics.Peripheral.PollingTrace
