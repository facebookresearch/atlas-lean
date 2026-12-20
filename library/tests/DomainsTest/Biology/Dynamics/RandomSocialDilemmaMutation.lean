/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.RandomSocialDilemmaMutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for equilibria of random replicator–mutator social dilemmas

The closed forms of `probEquilibria_randomSocialDilemma` at mutation probabilities where the square
roots are explicit: at `q = 4 / 9` (`√q = 2 / 3`, `√(1 - 2 q) = 1 / 3`) the formulas for
`q ≤ 4 / 9` give the rationals `p₃^SH = 59 / 125` and `p₃^PD = 1 / 40`, which are also the values
of the formulas for `q > 4 / 9` there; at `q = 1 / 4`, `q = 9 / 20` and `q = 49 / 100` the values
involve `√2`, `√5` or nothing. The probabilities of two equilibria at `q = 1 / 4` and `q = 1 / 3`,
the cubic for a positive `q`, the vanishing of `p₁^PD` at `q = 9 / 20` and of `p₁` and `p₃` in the
Snow-Drift and Harmony games at `q = 1 / 4`, the bound `p₃^PD ≤ q / (2 (1 - q))`, the counts and
roots without mutation for a Snow-Drift and a Prisoner's Dilemma game, the exception `T = 1`,
`S = 0` without mutation, where every `x ∈ [0, 1]` is an equilibrium, and a Stag Hunt game with the
three equilibria `0`, `1 / 2` and `4 / 5` at `q = 1 / 10`, whose payoff point lies in `D`.
-/

namespace DomainsTest.Biology.Dynamics.RandomSocialDilemmaMutation

open MeasureTheory Set
open Domains.Biology.Dynamics.RandomSocialDilemmaMutation
open Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma

private theorem sqrt_four_ninths : √(4 / 9 : ℝ) = 2 / 3 := by
  rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_one_ninth : √(1 - 2 * (4 / 9) : ℝ) = 1 / 3 := by
  rw [show (1 - 2 * (4 / 9) : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_one_fourth : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_one_half : √(1 - 2 * (1 / 4) : ℝ) = √2 / 2 := by
  rw [show (1 - 2 * (1 / 4) : ℝ) = 2 * (1 / 2) ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

private theorem sqrt_nine_twentieths : √(9 / 20 : ℝ) = 3 * √5 / 10 := by
  rw [show (9 / 20 : ℝ) = 5 * (3 / 10) ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

private theorem sqrt_49_100 : √(49 / 100 : ℝ) = 7 / 10 := by
  rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- `19 / 9 < √5 ≤ 5 / 2`, as `361 / 81 < 5 ≤ 25 / 4`, so `1 / 4 ≤ (3 - √5) / 2 < 4 / 9`.
private theorem sqrt_five_bounds : (1 / 4 : ℝ) ≤ (3 - √5) / 2 ∧ (3 - √5) / 2 < 4 / 9 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

-- At `q = 4 / 9` the formulas for `q ≤ 4 / 9` give `p₃^SH = 59 / 125` and `p₃^PD = 1 / 40`.
example : probEquilibria .stagHunt (4 / 9) 3 = 59 / 125 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨hSH, -⟩ := hThree (4 / 9) (by norm_num) (by norm_num)
  rw [hSH.2.2 le_rfl, sqrt_four_ninths, sqrt_one_ninth]
  norm_num

example : probEquilibria .prisonersDilemma (4 / 9) 3 = 1 / 40 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨-, hPD⟩ := hThree (4 / 9) (by norm_num) (by norm_num)
  rw [hPD.2.2.1 sqrt_five_bounds.2 le_rfl, sqrt_four_ninths, sqrt_one_ninth]
  norm_num

-- The formulas for `q > 4 / 9` give the same values at `q = 4 / 9`.
example : (1 : ℝ) - 4 / 9 / (2 * (1 - 4 / 9)) - 8 * √(4 / 9) * (1 - 2 * (4 / 9)) ^ 2 /
    (3 * (1 - 4 / 9) ^ 3) = 59 / 125 ∧
    (1 - 2 * (4 / 9 : ℝ)) ^ 2 / (2 * (4 / 9) * (1 - 4 / 9)) = 1 / 40 := by
  rw [sqrt_four_ninths]
  constructor <;> norm_num

-- At `q = 1 / 4 ≤ (3 - √5) / 2`, where `√q = 1 / 2` and `√(1 - 2 q) = √2 / 2`:
-- `p₃^SH = 341 / 81 - 8 √2 / 3` and `p₃^PD = 8 √2 / 3 - 181 / 48`.
example : probEquilibria .stagHunt (1 / 4) 3 = 341 / 81 - 8 * √2 / 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨hSH, -⟩ := hThree (1 / 4) (by norm_num) (by norm_num)
  rw [hSH.2.2 (by norm_num), sqrt_one_fourth, sqrt_one_half]
  ring

example : probEquilibria .prisonersDilemma (1 / 4) 3 = 8 * √2 / 3 - 181 / 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨-, hPD⟩ := hThree (1 / 4) (by norm_num) (by norm_num)
  rw [hPD.2.2.2.1 sqrt_five_bounds.1, sqrt_one_half]
  ring

-- The bound `p₃^PD ≤ q / (2 (1 - q)) = 1 / 6` at `q = 1 / 4`, and `8 √2 / 3 - 181 / 48 ≤ 1 / 6`
-- directly, from `√2 ^ 2 = 2`.
example : probEquilibria .prisonersDilemma (1 / 4) 3 ≤ 1 / 6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨-, hPD⟩ := hThree (1 / 4) (by norm_num) (by norm_num)
  have h := hPD.2.2.2.2
  norm_num at h
  exact h

example : 8 * √2 / 3 - 181 / 48 ≤ (1 / 6 : ℝ) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

-- At `q = 9 / 20 > 4 / 9`: `p₃^SH = 13 / 22 - 64 √5 / 1331` and `p₃^PD = 2 / 99`.
example : probEquilibria .stagHunt (9 / 20) 3 = 13 / 22 - 64 * √5 / 1331 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨hSH, -⟩ := hThree (9 / 20) (by norm_num) (by norm_num)
  rw [hSH.2.1 (by norm_num), sqrt_nine_twentieths]
  ring

example : probEquilibria .prisonersDilemma (9 / 20) 3 = 2 / 99 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨-, hPD⟩ := hThree (9 / 20) (by norm_num) (by norm_num)
  rw [hPD.2.1 (by norm_num)]
  norm_num

-- At `q = 9 / 20`, `p₂^PD = 97 / 99`, so `p₁^PD = 1 - 97 / 99 - 2 / 99 = 0`.
example : probEquilibria .prisonersDilemma (9 / 20) 1 = 0 := by
  obtain ⟨-, -, -, hTwo, -, -, -, -, -, hThree, hOne⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨-, hPD⟩ := hThree (9 / 20) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, -, hPD2⟩ := hTwo (9 / 20) (by norm_num) (by norm_num)
  rw [hOne .prisonersDilemma (9 / 20) (by norm_num), hPD2 (by norm_num), hPD.2.1 (by norm_num)]
  norm_num

-- `Area(D ∩ D₂) = (1 - 2 q) p₃^PD = 1 / 495` at `q = 9 / 20`.
example : volume.real (threeEquilibriaRegion (9 / 20) ∩ prisonersDilemmaTriangle (9 / 20)) =
    1 / 495 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨-, hPD⟩ := hThree (9 / 20) (by norm_num) (by norm_num)
  have h := hPD.1
  rw [hPD.2.1 (by norm_num)] at h
  norm_num at h
  linarith

-- At `q = 49 / 100`, where `√q = 7 / 10`: `p₃^SH = 409079 / 795906` and `p₃^PD = 2 / 2499`.
example : probEquilibria .stagHunt (49 / 100) 3 = 409079 / 795906 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨hSH, -⟩ := hThree (49 / 100) (by norm_num) (by norm_num)
  rw [hSH.2.1 (by norm_num), sqrt_49_100]
  norm_num

example : probEquilibria .prisonersDilemma (49 / 100) 3 = 2 / 2499 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hThree, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨-, hPD⟩ := hThree (49 / 100) (by norm_num) (by norm_num)
  rw [hPD.2.1 (by norm_num)]
  norm_num

-- Two equilibria at `q = 1 / 4`: `p₂^SD = p₂^H = 1`, `p₂^SH = 1 / 6` and `p₂^PD = 1 / 2`; at
-- `q = 1 / 3` both formulas give `p₂^PD = 3 / 4`.
example : probEquilibria .snowDrift (1 / 4) 2 = 1 ∧ probEquilibria .harmony (1 / 4) 2 = 1 ∧
    probEquilibria .stagHunt (1 / 4) 2 = 1 / 6 ∧
    probEquilibria .prisonersDilemma (1 / 4) 2 = 1 / 2 := by
  obtain ⟨-, -, -, hTwo, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨h1, h2, -, -, -, -, h3, h4, -⟩ := hTwo (1 / 4) (by norm_num) (by norm_num)
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h3]; norm_num
  · rw [h4 (by norm_num)]; norm_num

example : probEquilibria .prisonersDilemma (1 / 3) 2 = 3 / 4 := by
  obtain ⟨-, -, -, hTwo, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨-, -, -, -, -, -, -, h4, h5⟩ := hTwo (1 / 3) (by norm_num) (by norm_num)
  have e1 := h4 le_rfl
  have e2 := h5 le_rfl
  norm_num at e1 e2
  exact e1

-- Without mutation: the Snow-Drift game `T = 3 / 2`, `S = 1 / 2` has three equilibria, with
-- `ẋ = x (x - 1 / 2) (x - 1)`, which is `3 / 64` at `x = 1 / 4`, and the Prisoner's Dilemma
-- `T = 3 / 2`, `S = -1 / 2` has two.
example : numEquilibria (3 / 2) (1 / 2) 0 = 3 := by
  obtain ⟨-, -, -, -, -, -, hThree0, -⟩ := probEquilibria_randomSocialDilemma
  exact hThree0 _ _ (Or.inl (by norm_num [SocialDilemma.Ordering]))

example : numEquilibria (3 / 2) (-1 / 2) 0 = 2 := by
  obtain ⟨-, -, -, -, -, -, -, hTwo0, -⟩ := probEquilibria_randomSocialDilemma
  exact hTwo0 _ _ (Or.inl (by norm_num [SocialDilemma.Ordering]))

example :
    replicatorMutatorField (payoff (3 / 2) (1 / 2)).mulVec (mutation 0) ![1 / 4, 1 - 1 / 4] 0 =
      3 / 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, hEx, -⟩ := probEquilibria_randomSocialDilemma
  rw [hEx]
  norm_num

-- The roots without mutation for `T = 3 / 2`, `S = 1 / 2`: `0`, `1` and `S / (T + S - 1) = 1 / 2`.
example (x : ℝ) :
    replicatorMutatorField (payoff (3 / 2) (1 / 2)).mulVec (mutation 0) ![x, 1 - x] 0 = 0 ↔
      x = 0 ∨ x = 1 ∨ x = 1 / 2 := by
  obtain ⟨-, -, -, -, -, hRoots, -⟩ := probEquilibria_randomSocialDilemma
  rw [hRoots _ _ x (by norm_num)]
  norm_num

-- One and three equilibria have probability `0` in the Snow-Drift and Harmony games, here at
-- `q = 1 / 4`, and `p₁ = 1 - p₂ - p₃` holds there with `1 - 1 - 0 = 0`.
example : probEquilibria .snowDrift (1 / 4) 1 = 0 ∧ probEquilibria .snowDrift (1 / 4) 3 = 0 ∧
    probEquilibria .harmony (1 / 4) 1 = 0 ∧ probEquilibria .harmony (1 / 4) 3 = 0 := by
  obtain ⟨-, -, -, hTwo, -⟩ := probEquilibria_randomSocialDilemma
  obtain ⟨-, -, h1, h2, h3, h4, -⟩ := hTwo (1 / 4) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3, h4⟩

example : probEquilibria .snowDrift (1 / 4) 1 =
    1 - probEquilibria .snowDrift (1 / 4) 2 - probEquilibria .snowDrift (1 / 4) 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hOne⟩ := probEquilibria_randomSocialDilemma
  exact hOne .snowDrift (1 / 4) (by norm_num)

-- `x = 0` is an equilibrium, and for `q = 1 / 4` there are one, two or three.
example : (0 : ℝ) ∈ equilibria (3 / 2) (-1 / 2) (1 / 4) ∧
    (numEquilibria (3 / 2) (-1 / 2) (1 / 4) = 1 ∨ numEquilibria (3 / 2) (-1 / 2) (1 / 4) = 2 ∨
      numEquilibria (3 / 2) (-1 / 2) (1 / 4) = 3) := by
  obtain ⟨-, hZero, hMem, -⟩ := probEquilibria_randomSocialDilemma
  exact ⟨hZero _ _ _, hMem _ _ _ (by norm_num) (Or.inl (by norm_num))⟩

-- The exception: without mutation, `T = 1` and `S = 0` make every `x ∈ [0, 1]` an equilibrium,
-- so the set is infinite and `numEquilibria 1 0 0 = 0` (`Set.ncard` of an infinite set).
example : equilibria 1 0 0 = Icc 0 1 := by
  ext x
  simp only [mem_equilibria_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, by ring⟩⟩

example : numEquilibria 1 0 0 = 0 := by
  have h : equilibria 1 0 0 = Icc 0 1 := by
    ext x
    simp only [mem_equilibria_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, by ring⟩⟩
  rw [numEquilibria, h, (Set.Icc_infinite zero_lt_one).ncard]

-- The cubic for every `q`: at `q = 1 / 10`, `T = 1 / 2` and `S = -1 / 2` it is
-- `-x³ + 13 x² / 10 - 2 x / 5 = -x (x - 1 / 2) (x - 4 / 5)`, which vanishes at `x = 4 / 5`, an
-- equilibrium, and is `-11 / 320` at `x = 1 / 4`.
example :
    replicatorMutatorField (payoff (1 / 2) (-1 / 2)).mulVec (mutation (1 / 10)) ![1 / 4, 1 - 1 / 4]
      0 = -11 / 320 ∧ (4 / 5 : ℝ) ∈ equilibria (1 / 2) (-1 / 2) (1 / 10) := by
  obtain ⟨hCubic, -⟩ := probEquilibria_randomSocialDilemma
  refine ⟨?_, ((hCubic _ _ _ _).2).2 ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
  rw [(hCubic _ _ _ _).1]
  norm_num

-- A Stag Hunt game with three equilibria: at `q = 1 / 10`, `T = 1 / 2` and `S = -1 / 2` give
-- `c = -2 / 5`, `X = -1 / 2` and `X² + 4 q c = 9 / 100`, and the quadratic factor is
-- `-(x - 1 / 2) (x - 4 / 5)`; the point `(X, Y) = (-1 / 2, -1 / 2)` lies in `D`.
example : numEquilibria (1 / 2) (-1 / 2) (1 / 10) = 3 := by
  rw [numEquilibria_eq (by norm_num)]
  norm_num [cTerm, xTerm, delta]

example : (1 / 2 : ℝ) ∈ equilibria (1 / 2) (-1 / 2) (1 / 10) ∧
    (4 / 5 : ℝ) ∈ equilibria (1 / 2) (-1 / 2) (1 / 10) := by
  simp only [mem_equilibria_iff, mem_Icc]
  norm_num

example : ((-1 / 2 : ℝ), (-1 / 2 : ℝ)) ∈ threeEquilibriaRegion (1 / 10) := by
  norm_num [threeEquilibriaRegion]

end DomainsTest.Biology.Dynamics.RandomSocialDilemmaMutation
