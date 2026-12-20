/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.CompetingRiskIncidence
import Mathlib.Tactic.NormNum

/-!
# Disease risk with death as a competing risk checks

Disease and death hazards both equal to `1` on the ages `[0, 1]`: the event-free survival at age
`1` is `e⁻²`, and the disease risk by age `1` is `(1 - e⁻²) / 2`. With the hazards changing at
age `1`, the survival at the end of the second interval is the survival at age `1` times the
decay over the second interval.
-/

namespace DomainsTest.Biology.StatisticalGenetics.CompetingRiskIncidence

open Domains.Biology.StatisticalGenetics.CompetingRiskIncidence Set

/-- Unit hazards on `[0, 1]`: survival `e⁻²` at age `1`, and disease risk `(1 - e⁻²) / 2`. -/
example : eventFree (fun _ => 1) (fun _ => 1) 0 1 = Real.exp (-2) ∧
    diseaseRisk (fun _ => 1) (fun _ => 1) 0 0 1 = 1 / 2 * (1 - Real.exp (-2)) := by
  have h := diseaseRisk_piecewise_constant (lamA := fun _ => 1) (lamD := fun _ => 1) (N := 1)
    (c := fun k => (k : ℝ)) (α := fun _ => 1) (b := fun _ => 2)
    (by intro j hj; push_cast; linarith) (by intro j _; norm_num)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by norm_num)
  have hS0 : eventFree (fun _ => (1 : ℝ)) (fun _ => 1) 0 0 = 1 := by simp [eventFree]
  have hS1 := h.2.1 0 (by norm_num)
  norm_num [hS0] at hS1
  refine ⟨hS1, ?_⟩
  have hk := h.2.2 1 le_rfl
  norm_num [hS0, hS1] at hk
  rw [hk]

/-- Disease hazard `1` and death hazard `1` on `(0, 1]`, then `3` on `(1, 2]`: the survival at
age `2` is the survival at age `1` times `e⁻⁴`. -/
example :
    eventFree (fun _ => 1) (fun u => if u ≤ 1 then 1 else 3) 0 2 =
      eventFree (fun _ => 1) (fun u => if u ≤ 1 then 1 else 3) 0 1 * Real.exp (-4) := by
  have h := diseaseRisk_piecewise_constant
    (lamA := fun _ => 1) (lamD := fun u => if u ≤ 1 then 1 else 3) (N := 2)
    (c := fun k => (k : ℝ)) (α := fun _ => 1) (b := fun j => if j = 0 then 2 else 4)
    (by intro j hj; push_cast; linarith) (by intro j _; split_ifs <;> norm_num)
    (fun _ _ _ _ => rfl)
    (by
      intro j hj u hu
      interval_cases j
      · have : u ≤ 1 := by simpa using hu.2
        simp [this]; norm_num
      · have : ¬ u ≤ 1 := by have := hu.1; push_cast at this; linarith
        simp [this]; norm_num)
  have := h.2.1 1 (by norm_num)
  norm_num at this
  exact this

end DomainsTest.Biology.StatisticalGenetics.CompetingRiskIncidence
