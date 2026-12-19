/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.GameTheory.MondererShapleyCycle

namespace MathlibExtTest.GameTheory.MondererShapleyCycle

open MathlibExt.GameTheory

private def bits (x y : Bool) : Fin 2 → Bool := ![x, y]

private def square : UnilateralPath (fun _ : Fin 2 => Bool) 4 where
  profile := ![bits false false, bits true false, bits true true, bits false true, bits false false]
  mover := ![0, 1, 0, 1]
  step k := by
    apply isUnilateralStep_iff_ne_and_eq_update.mpr
    fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem square_closed : square.IsClosed :=
  square.isClosed_iff.mpr rfl

private theorem square_simple : square.IsSimpleClosed := by
  refine square.isSimpleClosed_iff.mpr ⟨square_closed, ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | exact False.elim (Bool.noConfusion (congrFun h (0 : Fin 2)))
    | exact False.elim (Bool.noConfusion (congrFun h (1 : Fin 2)))

/-- An identical-interest game: every player's payoff is `1` on `11` and `0` otherwise. -/
private def aligned : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff _ s := if s 0 = true ∧ s 1 = true then 1 else 0
  strategy_nonempty _ := ⟨false⟩

/-- The aligned game admits the exact potential `Φ s = -(payoff s)`. -/
private theorem aligned_hasPotential :
    ∃ Φ : (Fin 2 → Bool) → ℝ,
      PotentialGame.IsExactPotential (fun i s => -aligned.payoff i s) Φ :=
  ⟨fun s => -(if s 0 = true ∧ s 1 = true then (1 : ℝ) else 0), fun _ _ _ => rfl⟩

/-- Every closed path in the aligned game has zero integral (first condition). -/
example (m : ℕ) (γ : UnilateralPath (fun _ : Fin 2 => Bool) m)
    (hγ : γ.IsClosed) : γ.pathIntegral aligned = 0 := by
  obtain ⟨h1, -, -, -⟩ := mondererShapley_cycle_characterization aligned
  exact h1.mp aligned_hasPotential m γ hγ

/-- Every simple closed path in the aligned game has zero integral (second condition). -/
example (m : ℕ) (γ : UnilateralPath (fun _ : Fin 2 => Bool) m)
    (hγ : γ.IsSimpleClosed) : γ.pathIntegral aligned = 0 := by
  obtain ⟨-, h2, -, -⟩ := mondererShapley_cycle_characterization aligned
  exact h2.mp aligned_hasPotential m γ hγ

/-- The square integral vanishes in the aligned game (third condition). -/
example : square.pathIntegral aligned = 0 := by
  obtain ⟨-, -, h3, -⟩ := mondererShapley_cycle_characterization aligned
  exact h3.mp aligned_hasPotential square square_simple

/-- In order 00 → 10 → 11 → 01 → 00, the movers' payoff changes are 0, 1, -1, 0. -/
private theorem aligned_changes (k : Fin 4) :
    aligned.payoff (square.mover k) (square.profile k.succ) -
      aligned.payoff (square.mover k) (square.profile k.castSucc) =
      ![0, 1, -1, 0] k := by
  fin_cases k <;> norm_num [aligned, square, bits, Fin.succ, Fin.castSucc]

/-- Direct computation agrees: the square integral in the aligned game is zero. -/
example : square.pathIntegral aligned = 0 := by
  rw [square.pathIntegral_eq_sum aligned]
  simp_rw [aligned_changes]
  norm_num [Fin.sum_univ_succ]

/-- Every rectangle circulates to zero in the aligned game (fourth condition). -/
private theorem aligned_rect (i j : Fin 2) (_hij : i ≠ j) (s : Fin 2 → Bool)
    (a a' : Bool) (b b' : Bool) :
    let A := Function.update (Function.update s i a) j b
    let B := Function.update (Function.update s i a') j b
    let C := Function.update (Function.update s i a') j b'
    let D := Function.update (Function.update s i a) j b'
    (fun i s => -aligned.payoff i s) i B - (fun i s => -aligned.payoff i s) i A
    + (fun i s => -aligned.payoff i s) j C - (fun i s => -aligned.payoff i s) j B
    + (fun i s => -aligned.payoff i s) i D - (fun i s => -aligned.payoff i s) i C
    + (fun i s => -aligned.payoff i s) j A - (fun i s => -aligned.payoff i s) j D = 0 := by
  intro A B C D
  simp only [aligned]
  ring

/-- Rectangles imply a potential: the aligned game revisited through the fourth condition. -/
example : ∃ Φ : (Fin 2 → Bool) → ℝ,
    PotentialGame.IsExactPotential (fun i s => -aligned.payoff i s) Φ := by
  obtain ⟨-, -, -, h4⟩ := mondererShapley_cycle_characterization aligned
  exact h4.mpr aligned_rect

/-- Matching pennies: player 0 wins on match, player 1 on mismatch. -/
private def pennies : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff i s :=
    if i = 0 then (if s 0 = s 1 then (1 : ℝ) else -1)
    else (if s 0 = s 1 then (-1 : ℝ) else 1)
  strategy_nonempty _ := ⟨false⟩

/-- Every step of the square loses `2` for its mover in matching pennies. -/
private theorem pennies_changes (k : Fin 4) :
    pennies.payoff (square.mover k) (square.profile k.succ) -
      pennies.payoff (square.mover k) (square.profile k.castSucc) =
      ![-2, -2, -2, -2] k := by
  fin_cases k <;> norm_num [pennies, square, bits, Fin.succ, Fin.castSucc]

/-- The square integral in matching pennies is `-8`. -/
private theorem pennies_integral : square.pathIntegral pennies = -8 := by
  rw [square.pathIntegral_eq_sum pennies]
  simp_rw [pennies_changes]
  norm_num [Fin.sum_univ_succ]

/-- Matching pennies has no exact potential: the square integral is nonzero. -/
private theorem pennies_nopot : ¬ ∃ Φ : (Fin 2 → Bool) → ℝ,
    PotentialGame.IsExactPotential (fun i s => -pennies.payoff i s) Φ := by
  intro hcon
  obtain ⟨-, -, h3, -⟩ := mondererShapley_cycle_characterization pennies
  have h0 := h3.mp hcon square square_simple
  rw [pennies_integral] at h0
  norm_num at h0

/-- Hence some rectangle in matching pennies has nonzero circulation. -/
example : ¬ ∀ (i j : Fin 2), i ≠ j → ∀ (s : Fin 2 → Bool) (a a' : Bool) (b b' : Bool),
    let A := Function.update (Function.update s i a) j b
    let B := Function.update (Function.update s i a') j b
    let C := Function.update (Function.update s i a') j b'
    let D := Function.update (Function.update s i a) j b'
    (fun i s => -pennies.payoff i s) i B - (fun i s => -pennies.payoff i s) i A
    + (fun i s => -pennies.payoff i s) j C - (fun i s => -pennies.payoff i s) j B
    + (fun i s => -pennies.payoff i s) i D - (fun i s => -pennies.payoff i s) i C
    + (fun i s => -pennies.payoff i s) j A - (fun i s => -pennies.payoff i s) j D = 0 := by
  intro hrect
  obtain ⟨-, -, -, h4⟩ := mondererShapley_cycle_characterization pennies
  exact pennies_nopot (h4.mpr hrect)

end MathlibExtTest.GameTheory.MondererShapleyCycle
