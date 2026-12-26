/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HedgeGameRegret
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the regret of Hedge dynamics

`pennies`: matching pennies with costs `±1`, both players having two strategies. Over four rounds
at the tuned rate `√(log 2 / 4)`, the averaged play is a `√(log 2)`-coarse correlated
equilibrium, since `2 √(log 2 / 4) = √(log 2)`.

`lopsided`: player `0` has a single strategy and runs at rate `1`, which the tuned-rate theorem
allows; player `1` has two strategies and runs at the tuned rate. Player `0` has no regret.
-/

namespace CSLibExtTest.MachineLearning.HedgeGameRegret

open Finset Real
open scoped BigOperators
open Cslib.MachineLearning.Hedge
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist)
open MathlibExt.GameTheory.EmpiricalDeviations (mixedLoss)
open MathlibExt.GameTheory.NoRegretDynamics (IsCoarseCorrelatedEq)
open MathlibExt.GameTheory.Regret (externalRegret)

-- Matching pennies: player `0` pays `-1` on a match and `1` otherwise, player `1` the reverse.
private def pennies (i : Fin 2) (s : Fin 2 → Fin 2) : Set.Icc (-1 : ℝ) 1 :=
  ⟨if (s 0 = s 1 ↔ i = 0) then -1 else 1, by split_ifs <;> norm_num [Set.mem_Icc]⟩

-- The tuned rate for two strategies and four rounds.
private noncomputable def tunedRate (_ : Fin 2) : Set.Ioi (0 : ℝ) :=
  ⟨√(log 2 / 4), sqrt_pos.2 (div_pos (log_pos one_lt_two) four_pos)⟩

example : IsCoarseCorrelatedEq (fun j s => (pennies j s : ℝ))
    (𝔼 t : Fin 4, productDist fun j =>
      ⇑(gameDynamics (n := fun _ => 2) (fun _ => two_pos) pennies tunedRate t j).2.weights)
    √(log 2) := by
  have h := (externalRegret_gameDynamics_le_two_sqrt_and_isCoarseCorrelatedEq
    (n := fun _ : Fin 2 => 2) (fun _ => two_pos) pennies four_pos tunedRate
    fun _ _ => by norm_num [tunedRate]).2
  convert h using 1
  rw [ciSup_const]
  norm_num only [Nat.cast_ofNat]
  rw [sqrt_div (log_nonneg one_le_two), show (4 : ℝ) = 2 ^ 2 by norm_num,
    sqrt_sq zero_le_two]
  ring

-- Player `0` has one strategy, player `1` has two.
private def sizes : Fin 2 → ℕ := ![1, 2]

-- Rate `1` for the single-strategy player and the tuned rate for the other.
private noncomputable def lopsidedRate (i : Fin 2) : Set.Ioi (0 : ℝ) :=
  if i = 0 then ⟨1, one_pos⟩ else ⟨√(log 2 / 4), sqrt_pos.2 (div_pos (log_pos one_lt_two) four_pos)⟩

-- Any costs in `[-1, 1]`: here player `1` pays `1` for its second strategy.
private def lopsidedCost (i : Fin 2) (s : ∀ j, Fin (sizes j)) : Set.Icc (-1 : ℝ) 1 :=
  ⟨if i = 1 ∧ (s 1 : ℕ) = 1 then 1 else 0, by split_ifs <;> norm_num [Set.mem_Icc]⟩

private theorem sizes_pos : ∀ i, 0 < sizes i := by decide

example :
    haveI : Nonempty (Fin (sizes 0)) := ⟨⟨0, sizes_pos 0⟩⟩
    externalRegret
      (fun t : Fin 4 => ⇑(gameDynamics sizes_pos lopsidedCost lopsidedRate t 0).2.weights)
      (mixedLoss (fun j s => (lopsidedCost j s : ℝ))
        (fun t : Fin 4 => fun j =>
          ⇑(gameDynamics sizes_pos lopsidedCost lopsidedRate t j).2.weights)
        0) ≤ 0 := by
  have h := (externalRegret_gameDynamics_le_two_sqrt_and_isCoarseCorrelatedEq sizes_pos
    lopsidedCost four_pos lopsidedRate fun i hi => by
      fin_cases i
      · exact absurd hi (by decide)
      · norm_num [lopsidedRate, sizes]).1 0
  simpa [sizes] using h

end CSLibExtTest.MachineLearning.HedgeGameRegret
