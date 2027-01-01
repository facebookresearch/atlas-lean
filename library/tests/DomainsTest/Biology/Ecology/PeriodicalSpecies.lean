/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PeriodicalSpecies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the arithmetic fitness model of periodical species
-/

namespace DomainsTest.Biology.Ecology.PeriodicalSpecies

open Finset
open Domains.Biology.Ecology.PeriodFixedPoints
open Domains.Biology.Ecology.PeriodicalSpecies

/-! Periods `4` and `6`: over the years `1, …, 24` the first species emerges `6` times, the second
`4` times, and they emerge together in the years `12` and `24`. -/

example : ((Icc 1 (4 * 6)).filter fun t => 4 ∣ t ∧ 6 ∣ t) = {12, 24} := by decide

example : ((Icc 1 (4 * 6)).filter fun t => 4 ∣ t ∧ 6 ∣ t).card = Nat.gcd 4 6 :=
  (card_emergence_years (by decide) (by decide)).2.2

-- The definition, evaluated year by year, agrees with the closed form: for mutual avoidance the
-- first species scores `4 - 2 = 2` over its `6` emergences, the second `2 - 2 = 0` over `4`.
example : globalFitness (1, 1, -1, -1) 4 6 = (1 / 3, 0) := by decide +kernel

example : globalFitness (1, 1, -1, -1) 4 6 = (1 / 3, 0) := by
  rw [globalFitness_eq _ _ _ _ (by decide) (by decide)]
  norm_num

-- Equal periods: every emergence is a joint one.
example : globalFitness (0, -1, 1, 0) 5 5 = (1, 0) := by decide +kernel

/-! Mutual avoidance, `(1, 1, -1, -1)`: the coprime pair `(3, 4)` is a global fixed point, and the
pair `(4, 6)` is not even a `1`-fixed point, since the first species gains by moving to period `5`.
-/

example : IsGlobalFixedPoint (globalFitness (1, 1, -1, -1)) 3 4 :=
  mutualAvoidance_fixedPoints.1 3 4 (by decide) (by decide) (by decide)

example : ¬ IsPFixedPoint (globalFitness (1, 1, -1, -1)) 1 4 6 := by
  rintro ⟨-, -, h, -⟩
  have := h 5 (by decide) (by decide) (by decide)
  rw [globalFitness_eq _ _ _ _ (by decide) (by decide),
    globalFitness_eq _ _ _ _ (by decide) (by decide)] at this
  norm_num at this

/-! The dependence tuples. -/

example : IsGlobalFixedPoint (globalFitness (-1, 0, 1, 0)) 12 4 :=
  dependence_fixedPoints.1 12 4 (by decide) (by decide) (by decide)

example : IsGlobalFixedPoint (globalFitness (1, -1, 1, 0)) 3 9 :=
  dependence_fixedPoints.2.1 3 9 (by decide) (by decide) (by decide)

example : IsGlobalFixedPoint (globalFitness (0, -1, 1, 0)) 7 7 :=
  dependence_fixedPoints.2.2 7 (by decide)

/-! Competition, `(1, -1, -1, 0)`: the prime period `7` with `c₂ = 4`. -/

example : IsPFixedPoint (globalFitness (1, -1, -1, 0)) 1 7 4 :=
  competition_fixedPoints.2 7 4 (by norm_num) (by decide) (by decide)

example : ¬ IsGlobalFixedPoint (globalFitness (1, -1, -1, 0)) 7 4 :=
  competition_fixedPoints.1 7 4

/-! Predation, `(-1, 1, 1, -1)`: `(7, 5)` is a `1`-fixed point, since `5` divides none of `6`, `7`
and `8`, and the first species has fitness `2/5 - 1 < 0` there. At `(5, 3)` the prime `3` is
neither `4` nor `6` but divides `6`, and the first species gains by moving to period `6`. -/

example : IsPFixedPoint (globalFitness (-1, 1, 1, -1)) 1 7 5 ∧
    (globalFitness (-1, 1, 1, -1) 7 5).1 < 0 :=
  predatorPrey_fixedPoints.2 7 5 (by decide) (by norm_num) (by decide) (by decide) (by decide)

example : ¬ IsPFixedPoint (globalFitness (-1, 1, 1, -1)) 1 5 3 := by
  rintro ⟨-, -, h, -⟩
  have := h 6 (by decide) (by decide) (by decide)
  rw [globalFitness_eq _ _ _ _ (by decide) (by decide),
    globalFitness_eq _ _ _ _ (by decide) (by decide)] at this
  norm_num at this

/-! Tuples in one class have the same fixed points. -/

example : IsPFixedPoint (globalFitness (-1, 1, 1, -1)) 1 7 5 ↔
    IsPFixedPoint (globalFitness (0, 1, 1, -1)) 1 7 5 :=
  (isPFixedPoint_iff_within_classes 1 7 5).2.2.2.1

example : IsPFixedPoint (globalFitness (0, 1, 1, -1)) 1 7 5 :=
  (isPFixedPoint_iff_within_classes 1 7 5).2.2.2.1.1
    (predatorPrey_fixedPoints.2 7 5 (by decide) (by norm_num) (by decide) (by decide)
      (by decide)).1

-- Tuples whose signs differ can have different fixed points: with `(1, 1, 1, 1)` every fitness is
-- `1`, so `(4, 6)` is a global fixed point, but not even a `1`-fixed point for mutual avoidance.
example : IsGlobalFixedPoint (globalFitness (1, 1, 1, 1)) 4 6 ∧
    ¬ IsPFixedPoint (globalFitness (1, 1, -1, -1)) 1 4 6 := by
  have hone : ∀ c₁ c₂ : ℕ, 0 < c₁ → 0 < c₂ → globalFitness (1, 1, 1, 1) c₁ c₂ = (1, 1) := by
    intro c₁ c₂ h₁ h₂
    rw [globalFitness_eq _ _ _ _ h₁ h₂]
    have : (c₁ : ℚ) ≠ 0 := by positivity
    have : (c₂ : ℚ) ≠ 0 := by positivity
    ext <;> field_simp <;> push_cast <;> ring
  refine ⟨isGlobalFixedPoint_iff.2 ⟨by decide, by decide, fun c hc => ?_, fun c hc => ?_⟩, ?_⟩
  · rw [hone c 6 (by omega) (by decide), hone 4 6 (by decide) (by decide)]
  · rw [hone 4 c (by decide) (by omega), hone 4 6 (by decide) (by decide)]
  · rintro ⟨-, -, h, -⟩
    have := h 5 (by decide) (by decide) (by decide)
    rw [globalFitness_eq _ _ _ _ (by decide) (by decide),
      globalFitness_eq _ _ _ _ (by decide) (by decide)] at this
    norm_num at this

end DomainsTest.Biology.Ecology.PeriodicalSpecies
