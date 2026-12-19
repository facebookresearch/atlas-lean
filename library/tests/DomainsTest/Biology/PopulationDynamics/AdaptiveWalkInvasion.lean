/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.AdaptiveWalkInvasion
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the adaptive-walk invasion recursion

Three types on a path `0 — 1 — 2`, with distance `|i − j|`.
-/

open Finset Domains.Biology.PopulationDynamics.AdaptiveWalkInvasion

private def dist3 (i j : Fin 3) : ℕ := if i ≤ j then j.val - i.val else i.val - j.val

-- Exponents `ρ = (0, 1, 2)` and fitnesses `f = (−1, 1/2, 2)`: types 1 and 2 invade, with ratios
-- `ρ/f = 2` and `1`, so the invasion step is `1`, attained at type 2.
private def ρ3 : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 2

private noncomputable def f3 : Fin 3 → ℝ
  | 0 => -1
  | 1 => 1 / 2
  | 2 => 2

private theorem hne3 : (univ.filter fun y : Fin 3 => 0 < f3 y).Nonempty :=
  ⟨1, by simp [f3]⟩

example : invasionStep ρ3 f3 hne3 ≤ 1 := by
  unfold invasionStep
  have h := inf'_le (fun y => ρ3 y / f3 y) (s := univ.filter fun y : Fin 3 => 0 < f3 y)
    (mem_filter.mpr ⟨mem_univ (2 : Fin 3), by norm_num [f3]⟩)
  have e : ρ3 2 / f3 2 = 1 := by norm_num [ρ3, f3]
  exact le_of_le_of_eq h e

-- The invasion step multiplies each positive fitness into at most its exponent.
example : invasionStep ρ3 f3 hne3 * f3 1 ≤ ρ3 1 :=
  invasionStep_mul_le hne3 (by norm_num [f3])

-- Fitness of a type against a resident set, on a single resident.
example : invasionFitness (fun _ : Fin 3 => (3 : ℝ)) (fun _ _ => (1 : ℝ)) {0} (fun _ => (2 : ℝ)) 1
    = 1 := by
  simp [invasionFitness]; norm_num

-- The invader (type 2) reaches exponent 0 after a step `Δ = 1`.
private theorem hle3 : ∀ z, 0 < f3 z → (1 : ℝ) * f3 z ≤ ρ3 z := by
  intro z hz
  fin_cases z <;> first | (exfalso; norm_num [f3] at hz; done) | norm_num [f3, ρ3]

example : exponentStep dist3 ρ3 f3 1 2 = 0 :=
  exponentStep_invader dist3 (fun z => by fin_cases z <;> simp [dist3])
    (fun z => by fin_cases z <;> norm_num [ρ3]) (by norm_num) hle3 (by norm_num [f3, ρ3])

-- Type 1 ends at exponent `1/2`: `min (0 + 1 + 1, 1 + 0 − 1/2, 2 + 1 − 2) = 1/2`.
example : exponentStep dist3 ρ3 f3 1 1 = 1 / 2 := by
  unfold exponentStep
  apply le_antisymm
  · have h := inf'_le (fun z => ρ3 z + (dist3 z 1 : ℝ) - 1 * f3 z) (mem_univ (1 : Fin 3))
    have e : ρ3 1 + (dist3 1 1 : ℝ) - 1 * f3 1 = 1 / 2 := by norm_num [ρ3, f3, dist3]
    exact le_of_le_of_eq h e
  · rw [le_inf'_iff]
    intro z _
    fin_cases z <;> norm_num [ρ3, f3, dist3]

-- The invasion step is exactly `1`: the ratios are `ρ/f = 2` at type 1 and `1` at type 2.
private theorem step3 : invasionStep ρ3 f3 hne3 = 1 := by
  unfold invasionStep
  apply le_antisymm
  · have h := inf'_le (fun y => ρ3 y / f3 y) (s := univ.filter fun y : Fin 3 => 0 < f3 y)
      (mem_filter.mpr ⟨mem_univ (2 : Fin 3), by norm_num [f3]⟩)
    exact le_of_le_of_eq h (by norm_num [ρ3, f3])
  · rw [le_inf'_iff]
    intro z hz
    have hz' := (mem_filter.mp hz).2
    fin_cases z <;> first | (exfalso; norm_num [f3] at hz'; done) | norm_num [ρ3, f3]

-- The update with the actually computed step: the invader (type 2) lands on exponent 0.
example : exponentStep dist3 ρ3 f3 (invasionStep ρ3 f3 hne3) 2 = 0 := by
  rw [step3]
  exact exponentStep_invader dist3 (fun z => by fin_cases z <;> simp [dist3])
    (fun z => by fin_cases z <;> norm_num [ρ3]) (by norm_num) hle3 (by norm_num [f3, ρ3])

-- A strict off-diagonal winner: with type 1 fitness `−2`, only type 2 invades, the step is
-- `2 / 2 = 1`, and the terms for target 1 are `(2, 3, 1)`, so the minimum `1` comes from type 2
-- and not from the diagonal term `3`.
private noncomputable def f4 : Fin 3 → ℝ
  | 0 => -1
  | 1 => -2
  | 2 => 2

example : exponentStep dist3 ρ3 f4 1 1 = 1 := by
  unfold exponentStep
  apply le_antisymm
  · have h := inf'_le (fun z => ρ3 z + (dist3 z 1 : ℝ) - 1 * f4 z) (mem_univ (2 : Fin 3))
    exact le_of_le_of_eq h (by norm_num [ρ3, f4, dist3])
  · rw [le_inf'_iff]
    intro z _
    fin_cases z <;> norm_num [ρ3, f4, dist3]

-- A nonsymmetric competition kernel distinguishes `α y x` from `α x y`: type 1 feels resident 0
-- with strength 2, while type 0 feels type 1 with strength 1.
example : invasionFitness (fun _ : Fin 3 => (5 : ℝ)) (fun y x => if y = 1 ∧ x = 0 then 2 else 1)
    {0} (fun _ => (1 : ℝ)) 1 = 3 := by
  simp [invasionFitness]; norm_num
