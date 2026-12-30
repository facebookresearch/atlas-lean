/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SecondOrderConcentration
import Mathlib.Tactic.NormNum

/-!
# Tests for the second-order discounted future-state concentration coefficient

* One state and one action, with $\nu = \mu$ the law of that state: the coefficient is $1$ for every
  discount $0 \le \gamma < 1$.
* Two states, one action that moves to the second state, and $\nu = \mu$ the law of the first state:
  at discount $0$ the coefficient is $\infty$.

The first example assumes $0 \le \gamma < 1$; every other hypothesis is proved.
-/

open scoped ENNReal
open Convexity Cslib.Algorithms.Lean.MarkovDecision

-- The process with one state and one action.
private def oneState : MDP Unit Unit ℝ := ⟨fun _ _ => 0, fun _ _ _ => 1⟩

private lemma oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

example {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    secondOrderConcentration oneState γ (StdSimplex.single ()) (StdSimplex.single ()) = 1 := by
  obtain ⟨-, hlo, hhi, -⟩ := secondOrderConcentration_mem oneState_stochastic h0 h1
    (StdSimplex.single ()) (StdSimplex.single ())
  refine le_antisymm (hhi.trans (iSup_le fun m => iSup_le fun z => ?_)) hlo
  obtain ⟨-, hsum⟩ := futureStateWeights_stochastic oneState_stochastic (StdSimplex.single ())
    (m + 1) z.1
  simp only [Finset.univ_unique, Finset.sum_singleton] at hsum
  rw [show z.2 = () from rfl, hsum, StdSimplex.weights_apply_eq_one, futureWeightRatio]
  simp

-- The process with two states whose one action moves to the second state.
private def moveTrue : MDP Bool Unit ℝ :=
  ⟨fun _ _ => 0, fun _ _ y => if y then 1 else 0⟩

example :
    secondOrderConcentration moveTrue 0 (StdSimplex.single false) (StdSimplex.single false) =
      ∞ := by
  have hM : moveTrue.Stochastic :=
    ⟨fun _ _ y => by cases y <;> simp [moveTrue], fun _ _ => by simp [moveTrue]⟩
  obtain ⟨-, -, -, h⟩ := secondOrderConcentration_mem hM le_rfl zero_lt_one
    (StdSimplex.single false) (StdSimplex.single false)
  rw [h]
  refine top_le_iff.mp (le_trans (le_of_eq ?_)
    (futureWeightRatio_le_coefficient moveTrue _ _ 0 (fun _ _ => ()) true))
  have hq : futureStateWeights moveTrue (StdSimplex.single false) 1 (fun _ _ => ()) true = 1 := by
    simp [futureStateWeights, moveTrue, Matrix.vecMul, dotProduct, transitionMatrix]
  rw [hq]
  simp [StdSimplex.weights_single]
