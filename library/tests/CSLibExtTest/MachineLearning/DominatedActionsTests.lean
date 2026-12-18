/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.DominatedActions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Tests for multiplicative updates and dominated actions

* Hedge with rate `1` on two experts whose losses are `0` and `1` in every round: expert `1` is
  `1`-dominated by expert `0` (the point mass at `0`), so over any number of rounds Hedge puts total
  weight at most `1 / (1 - e^{-1})` on it; with no rounds the total is `0`.
* Polynomial weights with rate `1` on two experts whose losses are `0` and `1/2` in every round:
  over any horizon the total weight on expert `1` is at most `2`.
* For `ε = 1/4` and `m = 3`, a deterministic play over `6` rounds with nonpositive external regret
  plays action `2`, dominated by action `0` in every round, in `3` rounds.
-/

namespace CslibTest.MachineLearning.DominatedActions

open Finset Real Cslib.MachineLearning

/-- The losses of a round: `0` for expert `0` and `1` for expert `1`. -/
noncomputable def hedgeRound : Fin 2 → ℝ := ![0, 1]

-- Over `T` rounds, Hedge with rate `1` puts total weight at most `1 / (1 - e^{-1})` on expert `1`.
example (T : ℕ) :
    ∑ t ∈ range (List.replicate T hedgeRound).length,
      Hedge.weights 1 ((List.replicate T hedgeRound).take t) (fun _ => 1) 1 /
        Hedge.total (Hedge.weights 1 ((List.replicate T hedgeRound).take t) (fun _ => 1)) ≤
      1 / (1 - exp (-(1 * 1))) := by
  refine multiplicativeUpdates_dominatedWeight.{0}.1 one_pos one_pos ![1, 0] 1 _ ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_two]
  · intro ℓ hℓ
    rw [List.eq_of_mem_replicate hℓ]
    simp [hedgeRound, Fin.sum_univ_two]

-- With no rounds, Hedge puts no weight on expert `1`.
example : ∑ t ∈ range ([] : List (Fin 2 → ℝ)).length,
    Hedge.weights 1 (([] : List (Fin 2 → ℝ)).take t) (fun _ => 1) 1 /
      Hedge.total (Hedge.weights 1 (([] : List (Fin 2 → ℝ)).take t) (fun _ => 1)) = 0 := by
  simp

/-- The losses of polynomial weights: `0` for expert `0` and `1/2` for expert `1`, every round. -/
noncomputable def pwLoss : ℕ → Fin 2 → ℝ := fun _ => ![0, 1 / 2]

-- Over `T` rounds, polynomial weights with rate `1` puts total weight at most `2` on expert `1`.
example (T : ℕ) : ∑ t ∈ range T, PolynomialWeights.polynomialWeights 1 pwLoss t 1 ≤ 2 := by
  have h := multiplicativeUpdates_dominatedWeight.{0}.2.1 (K := Fin 2) one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) pwLoss 1 0 T (fun s _ i => by fin_cases i <;> norm_num [pwLoss])
    (fun s _ => by norm_num [pwLoss])
  norm_num at h
  exact h

-- For `ε = 1/4` and `m = 3`: six rounds, nonpositive external regret, action `2` played thrice.
example : ∃ (a : Fin (2 * 3) → Fin 3) (loss : Fin (2 * 3) → Fin 3 → ℝ),
    (∀ t b, 0 ≤ loss t b ∧ loss t b ≤ 1) ∧ (∀ t, loss t 0 + 1 / 4 ≤ loss t 2) ∧
    MathlibExt.GameTheory.Regret.externalRegret (fun t => Pi.single (a t) 1) loss ≤ 0 ∧
    #{t | a t = 2} = 3 :=
  multiplicativeUpdates_dominatedWeight.{0}.2.2 (by norm_num) (by norm_num) 3

end CslibTest.MachineLearning.DominatedActions
